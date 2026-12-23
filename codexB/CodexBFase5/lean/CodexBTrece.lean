import CodexBTablaTrece

/- Codex B · Imagen exacta de todas las hojas a reloj fijo.
   Trece es la primera fecha que cubre todas las unidades módulo tres. -/
namespace CodexBTrece
open Salidas Reinicios CodexBHojaV CodexBInversaHoja
variable {d y x : ℕ}

theorem levanta (h : y%3≠0) :
    ∃ q, Hoja q ∧ iterar 13 q=y ∧ 2≤peso 13 q ∧ peso 13 q≤4 ∧ 9*q<8192*y := by
  obtain ⟨a,z,w,p,b,u,l,r,g,e⟩ := CodexBTablaTrece.dato y h
  obtain ⟨k,v⟩ : ∃ k, y=a+3^(w+1)*k := ⟨_,by rw [←e,Nat.mod_add_div]⟩
  obtain ⟨f,t⟩ := alzar 13 z (3*k)
  refine ⟨z+2^13*(3*k),?_,?_,by rw [t,u];exact l,by rw [t,u];exact r,?_⟩
  · unfold Hoja at p ⊢
    clear f t b u
    norm_num
    omega
  · rw [f,u,b,v,pow_succ,mul_assoc]
  clear f t b u
  rw [v]
  have m : 27≤3^(w+1) := Nat.pow_le_pow_right (by decide : 0<3) (show 3≤w+1 by omega)
  have := Nat.mul_le_mul_right k m
  norm_num
  omega

theorem hojas (h : y%3≠0) (l : 13≤d) : ∃ q, Hoja q ∧ iterar d q=y ∧ 9*q<2^d*y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨q,t,e,_,_,u⟩ := levanta (CodexBPasoTernario.unidad y h k)
  exact ⟨q,t,by rw [sumar,e,CodexBPasoTernario.baja],by rw [pow_add,mul_assoc];exact u⟩

theorem imagen (l : 13≤d) : llega d y ↔ y%3≠0 := by
  constructor
  · cases d with
    | zero => omega
    | succ d => exact solo
  intro h
  obtain ⟨q,t,e,_⟩ := hojas h l
  exact ⟨q,t,e⟩

theorem menor : (∀ y, y%3≠0 → llega d y) ↔ 13≤d := by
  refine ⟨?_,fun l _ h=>(imagen l).mpr h⟩
  intro g
  by_contra! p
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show d≤12 by omega)
  obtain ⟨q,t,h⟩ := g _ (CodexBPasoTernario.unidad 196 (by decide) k)
  apply falta 0
  refine ⟨q,t,?_⟩
  rw [Nat.mul_zero,Nat.add_zero,e,sumar,h,CodexBPasoTernario.baja]

end CodexBTrece

#print axioms CodexBTrece.levanta
#print axioms CodexBTrece.hojas
#print axioms CodexBTrece.imagen
#print axioms CodexBTrece.menor

