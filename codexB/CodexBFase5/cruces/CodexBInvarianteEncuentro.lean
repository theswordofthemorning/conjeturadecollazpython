import CodexBVueltaAtajo

/- Codex B · Un ciclo permite cambiar una cita por otra. El determinante
   de las dos diferencias con la vuelta del ciclo no cambia. -/
namespace CodexBInvarianteEncuentro
open CodexBVueltaAtajo CodexBTrazo CodexBPerfilEncuentro Salidas Reinicios
noncomputable section
variable {x z y h w i j d e k l : ℕ}

def J (h w x z d e : ℕ) := (w:ℝ)*tiempo d e-h*impares x z d e

theorem proporcional (v : Vuelta z h w) (b : iterar (i+j) z=iterar i z) :
    h*peso j (iterar i z)=w*j := by
  obtain ⟨_,r,t⟩ := v
  have u : Trazo j (peso j (iterar i z)) (iterar i z) (iterar i z) :=
    ⟨by rwa [sumar] at b,rfl⟩
  have a := (repite (gira t i) j).2
  have c := (repite (gira u r) h).2
  rw [←sumar,Nat.add_comm r i] at a
  rw [←sumar,Nat.mul_comm j h] at c
  exact (Nat.mul_comm _ _).trans (c.symm.trans a)

theorem dos (v : Vuelta z h w) (b : iterar i z=iterar j z) :
    w*i+h*peso j z=w*j+h*peso i z := by
  have aux (a b : ℕ) (p : a≤b) (u : iterar a z=iterar b z) :
      w*a+h*peso b z=w*b+h*peso a z := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Cota.sumaPeso,Nat.mul_add,proporcional v u.symm,Nat.mul_add]
    omega
  rcases le_total i j with p|p
  · exact aux _ _ p b
  exact (aux _ _ p b.symm).symm

theorem constante (v : Vuelta z h w) (t : iterar d x=iterar e z)
    (u : iterar k x=iterar l z) : J h w x z d e=J h w x z k l := by
  have a : iterar (e+k) z=iterar (l+d) z := by
    rw [sumar,←t,←sumar,Nat.add_comm d,sumar,u,←sumar]
  have r : peso d x+peso k (iterar d x)=peso k x+peso d (iterar k x) :=
    by rw [←Cota.sumaPeso,←Cota.sumaPeso,Nat.add_comm]
  have c := dos v a
  rw [Cota.sumaPeso,Cota.sumaPeso,←t,←u] at c
  have g : w*(e+k)+h*(peso l z+peso d x)=w*(l+d)+h*(peso e z+peso k x) := by
    simp only [Nat.mul_add] at c ⊢
    have m := congrArg (fun n=>h*n) r
    simp only [Nat.mul_add] at m
    omega
  have G : (w:ℝ)*(e+k)+h*(peso l z+peso d x)=(w:ℝ)*(l+d)+h*(peso e z+peso k x) := by
    exact_mod_cast g
  unfold J tiempo impares
  linarith only [G]

theorem traslada (v : Vuelta z h w) (t : iterar d x=iterar e z) (q : ℕ) :
    ∃ k l, iterar k x=iterar l z ∧
      tiempo k l=tiempo d e-h*(q:ℝ) ∧
      impares x z k l=impares x z d e-w*(q:ℝ) := by
  obtain ⟨p,r,f⟩ := v
  let a := r+h*e-e
  have b : e+a=r+h*e := by unfold a;have := Nat.le_mul_of_pos_left e p;omega
  have c : iterar (e+a) z=iterar r z := by rw [b,sumar,(repite f e).1]
  refine ⟨d+a,e+a+h*q,?_,?_,?_⟩
  · rw [sumar (e+a),c,(repite f q).1,←c,sumar,sumar,t]
  · unfold tiempo
    push_cast
    ring
  rw [impares,Cota.sumaPeso (e+a),c,(repite f q).2,Cota.sumaPeso,Cota.sumaPeso,t]
  unfold impares
  push_cast
  ring

end
end CodexBInvarianteEncuentro
#print axioms CodexBInvarianteEncuentro.proporcional
#print axioms CodexBInvarianteEncuentro.dos
#print axioms CodexBInvarianteEncuentro.constante
#print axioms CodexBInvarianteEncuentro.traslada
