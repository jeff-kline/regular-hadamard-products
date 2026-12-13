.PHONY: verify periods products design tables paper lean
PYTHON ?= python3
CXX ?= c++
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH = 1797163200
export FORCE_SOURCE_DATE = 1
export TZ = UTC

# Runs every check below and compares each output with its pinned transcript.
verify: periods products design tables

# The five eight-class field certificates of Section 6 (C++17, no libraries).
periods:
	@mkdir -p build
	@$(CXX) -std=c++17 -O3 code/periods.cpp -o build/periods
	@build/periods > build/periods.txt
	@diff -u evidence/periods.txt build/periods.txt
	@echo 'periods MATCH'

# Exact checks of the products, the nine examples and the order-324 matrix (NumPy).
products:
	@mkdir -p build
	@$(PYTHON) code/verify_products.py > build/products.txt
	@diff -u evidence/products.txt build/products.txt
	@echo 'products MATCH'

# Weak amicability at orders 9, 121, 361, 729 and the order-72 design (NumPy).
design:
	@mkdir -p build
	@$(PYTHON) code/verify_design.py > build/design.txt
	@diff -u evidence/design.txt build/design.txt
	@echo 'design MATCH'

# Printed sign strings, period rows and example rows against the scripts and transcripts.
tables:
	@mkdir -p build
	@$(PYTHON) code/check_tables.py > build/tables.txt
	@diff -u evidence/tables.txt build/tables.txt
	@echo 'tables MATCH'

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf

# Lean formalization (needs elan); the workflow .github/workflows/lean.yml runs the same build.
lean:
	cd lean && lake exe cache get && lake build RegProd && lake env lean RegProdAudit.lean
