import LRATCatcher.Reflect

/-! Scale probe: one real Erdos-934 d=3 cube (profile (4,6,4)), 2633 vars,
    7588 clauses, 610 KB LRAT.  Measures kernel mode against native mode. -/

namespace LRATCatcher.H934

lrat_reflect +kernel d3_4_6_4_kernel "h934/cube_d3_4_6_4.cnf" "h934/cube_d3_4_6_4.lrat"

#print axioms d3_4_6_4_kernel

end LRATCatcher.H934
