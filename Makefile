CXX ?= g++
CXXFLAGS ?= -O2
WARNFLAGS ?= -std=c++17 -Wall -Wextra -Wpedantic
PYTHON ?= python3
GMP_INC ?=
GMP_LIB ?=
BUILD_DIR ?= /tmp/lp-visibility-build

COMMA := ,
GMP_CPPFLAGS := $(if $(GMP_INC),-I$(GMP_INC),)
GMP_LDFLAGS := $(if $(GMP_LIB),-L$(GMP_LIB) -Wl$(COMMA)-rpath$(COMMA)$(GMP_LIB),)

.PHONY: test test-python test-cpp test-lean clean

test: test-python test-cpp

test-python:
	$(PYTHON) -m unittest discover -s bench -v
	$(PYTHON) bench/check_price_tree.py
	$(PYTHON) bench/check_chord_profiles.py

test-cpp:
	mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $(WARNFLAGS) -Iinclude bench/screen_test.cpp -o $(BUILD_DIR)/screen_test
	$(BUILD_DIR)/screen_test
	$(CXX) $(CXXFLAGS) $(WARNFLAGS) -Iinclude bench/graph_dictionary_test.cpp -o $(BUILD_DIR)/graph_dictionary_test
	$(BUILD_DIR)/graph_dictionary_test
	$(CXX) $(CXXFLAGS) $(WARNFLAGS) -Iinclude $(GMP_CPPFLAGS) bench/transport_test.cpp $(GMP_LDFLAGS) -lgmpxx -lgmp -o $(BUILD_DIR)/transport_test
	$(BUILD_DIR)/transport_test
	$(CXX) $(CXXFLAGS) $(WARNFLAGS) -Iinclude $(GMP_CPPFLAGS) bench/farkas_test.cpp $(GMP_LDFLAGS) -lgmpxx -lgmp -o $(BUILD_DIR)/farkas_test
	$(BUILD_DIR)/farkas_test
	$(CXX) $(CXXFLAGS) $(WARNFLAGS) -Iinclude $(GMP_CPPFLAGS) bench/optimal_test.cpp $(GMP_LDFLAGS) -lgmpxx -lgmp -o $(BUILD_DIR)/optimal_test
	$(BUILD_DIR)/optimal_test

test-lean:
	lake build

clean:
	rm -rf $(BUILD_DIR)
