import CodexBTablaDeExpansion

/- Codex B · La cota comprueba 19683 restos, incluyendo cada
   posible trito perdido al tomar la preimagen impar. -/
namespace CodexBCertificaExpansion
open CodexBTablaDeExpansion
set_option maxRecDepth 30000
set_option maxHeartbeats 400000000
set_option Elab.async false

private theorem e0 : parte 0=true := by decide +kernel
private theorem e1 : parte 1=true := by decide +kernel
private theorem e2 : parte 2=true := by decide +kernel
private theorem e3 : parte 3=true := by decide +kernel
private theorem e4 : parte 4=true := by decide +kernel
private theorem e5 : parte 5=true := by decide +kernel
private theorem e6 : parte 6=true := by decide +kernel
private theorem e7 : parte 7=true := by decide +kernel
private theorem e8 : parte 8=true := by decide +kernel
private theorem e9 : parte 9=true := by decide +kernel
private theorem e10 : parte 10=true := by decide +kernel
private theorem e11 : parte 11=true := by decide +kernel
private theorem e12 : parte 12=true := by decide +kernel
private theorem e13 : parte 13=true := by decide +kernel
private theorem e14 : parte 14=true := by decide +kernel
private theorem e15 : parte 15=true := by decide +kernel
private theorem e16 : parte 16=true := by decide +kernel
private theorem e17 : parte 17=true := by decide +kernel
private theorem e18 : parte 18=true := by decide +kernel
private theorem e19 : parte 19=true := by decide +kernel
private theorem e20 : parte 20=true := by decide +kernel
private theorem e21 : parte 21=true := by decide +kernel
private theorem e22 : parte 22=true := by decide +kernel
private theorem e23 : parte 23=true := by decide +kernel
private theorem e24 : parte 24=true := by decide +kernel
private theorem e25 : parte 25=true := by decide +kernel
private theorem e26 : parte 26=true := by decide +kernel

theorem partes : (List.range 27).all parte=true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26].all parte=true
  simp only [List.all_cons,List.all_nil,Bool.true_and,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26]

theorem todas {r : ℕ} (l : r<19683) : vale r=true := by
  have f := List.all_eq_true.mp partes (r/729) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp f (r%729) (List.mem_range.mpr (by omega))
  rwa [add_comm,Nat.mod_add_div] at g

end CodexBCertificaExpansion
#print axioms CodexBCertificaExpansion.partes
#print axioms CodexBCertificaExpansion.todas
