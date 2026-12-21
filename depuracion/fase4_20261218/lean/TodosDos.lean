import TablaDos

/- En cada padre original se certifica una clase binaria con reloj
   variable. El enunciado no exige que las fechas sean uniformes. -/
namespace DosPar
open QuinceMenos Salidas
variable {r : ℕ}

theorem por_padre (hr : r∈pendientes) :
    ∃ b≤56, ∃ u<2^b, ∃ l≤67, ∃ z, prueba (inicio r u) z (16+b) l=true := by
  obtain ⟨lista,f,g⟩ := panel
  rw [←f] at hr
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hr
  have w := List.all_eq_true.mp g x h
  rw [fila,Bool.and_eq_true,decide_eq_true_eq] at w
  exact ⟨_,w.1.1,_,w.1.2.1,_,w.1.2.2,_,w.2⟩

theorem todas (hr : r∈pendientes) :
    ∃ b≤56, ∃ u<2^b, ∃ l≤67, ∃ z p, ∀ q,
      dos (inicio r (u+2^b*q)) (16+b) l (z+p*q) ∧
      Precio.Baja (inicio r (u+2^b*q)) := by
  obtain ⟨b,k,u,t,l,m,z,f⟩ := por_padre hr
  exact ⟨b,k,u,t,l,m,z,asiste z l (16+b) (inicio r u),
      fun q => ⟨casilla f q,baja (casilla f q)⟩⟩

theorem comunes (hr : r∈pendientes) :
    ∃ u<2^56, ∀ q, Precio.Baja (r+589824*(u+2^56*q)) := by
  obtain ⟨b,k,u,t,_,_,_,_,h⟩ := todas hr
  refine ⟨u,lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) k),fun q => ?_⟩
  have w : 2^56*q=2^b*(2^(56-b)*q) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le k]
  rw [w]
  exact (h _).2

#print axioms por_padre
#print axioms todas
#print axioms comunes
end DosPar
