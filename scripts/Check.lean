import CVQKD

/-! Inspect the complete statements and the transitive axiom dependencies. -/
set_option pp.deepTerms true

#print CVQKD.Discrete.DiscreteSecurity
#print CVQKD.Discrete.IntervalTest
#print CVQKD.Discrete.FixedTilt

#check @CVQKD.Discrete.single_mode_score_iff
#print axioms CVQKD.Discrete.single_mode_score_iff

#check @CVQKD.Discrete.canonical_duplicates
#print axioms CVQKD.Discrete.canonical_duplicates

#check @CVQKD.Discrete.Tests.discrete_security
#print axioms CVQKD.Discrete.Tests.discrete_security

#check @CVQKD.Discrete.Tests.radial_covariance_security
#print axioms CVQKD.Discrete.Tests.radial_covariance_security

#check @CVQKD.Discrete.Tests.refined_security
#print axioms CVQKD.Discrete.Tests.refined_security

#check @CVQKD.Discrete.Tests.three_radius_ledger
#print axioms CVQKD.Discrete.Tests.three_radius_ledger

#check @CVQKD.Discrete.Tests.seven_radius_ledger
#print axioms CVQKD.Discrete.Tests.seven_radius_ledger
