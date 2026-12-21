import CentroSocio

/- Palabras con exactamente k entradas impares que llevan a 2 por F.
   El tiempo mínimo se toma entre todos los orígenes positivos. -/
namespace FinalDos
open PuenteFases
variable {g h k d m x : ℕ}

theorem suma_ref (i l z : ℕ) :
    referencia (i+l) z=referencia l (referencia i z) ∧
    peso (i+l) z=peso i z+peso l (referencia i z) := by
  induction i generalizing z with
  | zero => simp [referencia,peso]
  | succ i ih =>
    rw [Nat.succ_add,referencia,peso,referencia,peso,(ih _).1,(ih _).2]
    exact ⟨rfl,by omega⟩

theorem clases : ∀ x : Fin 9, x.val%3≠0 →
    ∃ t : Fin 6, (2^(t.val+1)*x.val)%9=2 := by decide +kernel

theorem deshace (h : x%3≠0) :
    ∃ t<6, ∃ y>0, y%3=1 ∧ y%2=1 ∧ 3*y=2^(t+1)*x+1 := by
  obtain ⟨i,e⟩ := clases ⟨x%9,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
  have f : (2^(i.val+1)*x)%9=2 := by
    rw [Nat.mul_mod,←Nat.mod_mod x 9,←Nat.mul_mod]
    exact e
  have b : 2^(i.val+1)*x=2*(2^i.val*x) := by rw [pow_succ',mul_assoc]
  exact ⟨i.val,i.isLt,(2^(i.val+1)*x+1)/3,by omega,by omega,by omega,by omega⟩

theorem dobles (i x : ℕ) : referencia i (2^i*x)=x ∧ peso i (2^i*x)=0 := by
  induction i with
  | zero => simp [referencia,peso]
  | succ i ih =>
    rw [referencia,peso,pow_succ',mul_assoc]
    simpa [F] using ih

theorem grupo (a : x%3≠0) :
    ∃ i≤6, ∃ y>0, y%3≠0 ∧ referencia i y=x ∧ peso i y=1 := by
  obtain ⟨t,l,y,b,c,p,h⟩ := deshace a
  rw [pow_succ',mul_assoc] at h
  have e : F y=2^t*x := by rw [F];split <;> omega
  refine ⟨t+1,by omega,y,b,by omega,?_⟩
  rw [referencia,peso,e,p,(dobles _ _).1,(dobles _ _).2]
  exact ⟨rfl,rfl⟩

def llega (k d m : ℕ) := 0<m ∧ referencia d m=2 ∧ peso d m=k

theorem siempre (k : ℕ) : ∃ d≤6*k, ∃ m, llega k d m ∧ m%3≠0 := by
  induction k with
  | zero => exact ⟨0,le_rfl,2,⟨by decide,rfl,rfl⟩,by decide⟩
  | succ k ih =>
    obtain ⟨d,h,m,⟨_,b,c⟩,e⟩ := ih
    obtain ⟨i,hi,y,t,p,q,s⟩ := grupo e
    exact ⟨i+d,by omega,y,⟨t,by rw [(suma_ref _ _ _).1,q,b],
      by rw [(suma_ref _ _ _).2,q,s,c,add_comm]⟩,p⟩

def primero (k d : ℕ) := (∃ m, llega k d m) ∧ ∀ i m, llega k i m → d ≤ i

theorem existe (k : ℕ) : ∃ d≤6*k, primero k d := by
  classical
  obtain ⟨l,c,m,a,_⟩ := siempre k
  have f : ∃ j, ∃ m, llega k j m := ⟨l,m,a⟩
  exact ⟨Nat.find f,(Nat.find_min' f (show ∃ u, llega k l u from ⟨m,a⟩)).trans c,
    Nat.find_spec f,fun i u s => Nat.find_min' f ⟨u,s⟩⟩

#print axioms clases
#print axioms grupo
#print axioms siempre
#print axioms existe
end FinalDos
