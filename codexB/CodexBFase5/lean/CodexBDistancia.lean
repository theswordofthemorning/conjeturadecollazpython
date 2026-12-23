import CodexBMismoPaso

/- Codex B · Reducir una distancia manteniendo el mismo número
   de entradas impares en los tramos de igual longitud. -/
namespace CodexBDistancia
open Salidas Reinicios CodexBMismoPaso
variable {x y p d : ℕ}

theorem par (a : x%2=0) : 2*iterar 1 x=x ∧ peso 1 x=0 := by
  simp [iterar,peso,T,a]
  omega

theorem uno (a : x%4=1) : 4*iterar 2 x=3*x+1 ∧ peso 2 x=1 := by
  have f : T x=(3*x+1)/2 := by unfold T;split <;> omega
  have g : (T x)%2=0 := by omega
  obtain ⟨v,t⟩ := par g
  rw [iterar,peso,t]
  omega

theorem dos (a : x%4=2) : 4*iterar 2 x=3*x+2 ∧ peso 2 x=1 := by
  have f : T x=x/2 := by unfold T;split <;> omega
  have g : (T x)%2=1 := by omega
  have v : T (T x)=(3*T x+1)/2 := by unfold T at *;split_ifs at * <;> omega
  change 4*T (T x)=_ ∧ _
  simp only [peso,g]
  omega

theorem vecinos (a : x%8=4) : Igual 3 x (x+1) := by
  have f : T x=x/2 := by unfold T;split <;> omega
  have g : T (x+1)=(3*x+4)/2 := by unfold T;split <;> omega
  obtain ⟨v,t⟩ := dos (x:=T x) (by omega)
  obtain ⟨l,i⟩ := par (x:=T (x+1)) (by omega)
  obtain ⟨h,j⟩ := par (x:=iterar 1 (T (x+1))) (by omega)
  rw [←sumar] at h
  have e := Cota.sumaPeso 1 1 (T (x+1))
  change iterar 2 (T x)=iterar 2 (T (x+1)) ∧
    x%2+peso 2 (T x)=(x+1)%2+peso 2 (T (x+1))
  norm_num at e h
  omega

theorem positivo (p x d : ℕ) : Afin p p x (x+d) := by
  induction d using Nat.strong_induction_on generalizing p x with
  | h d ih =>
  by_cases a : d=0
  · subst d
    exact ⟨0,0,rfl,rfl⟩
  by_cases u : d=1
  · subst d
    obtain ⟨t,h⟩ := elige p x 4
    have r := vecinos h
    rw [add_right_comm x (3^p*t)] at r
    exact ⟨3,t,r.1,congrArg (p+·) r.2⟩
  by_cases b : d%2=0
  · obtain ⟨t,g⟩ := elige p x 0
    obtain ⟨e,k⟩ := par (x:=x+3^p*t) (by omega)
    obtain ⟨f,l⟩ := par (x:=x+d+3^p*t) (by omega)
    apply antes 1 t
    rw [k,l,show iterar 1 (x+d+3^p*t)=iterar 1 (x+3^p*t)+d/2 by omega]
    exact ih (d/2) (by omega) _ _
  by_cases r : d%4=1
  · obtain ⟨t,g⟩ := elige p x 1
    obtain ⟨e,k⟩ := uno (x:=x+3^p*t) (by omega)
    obtain ⟨f,l⟩ := dos (x:=x+d+3^p*t) (by omega)
    apply antes 2 t
    rw [k,l,show iterar 2 (x+d+3^p*t)=iterar 2 (x+3^p*t)+(3*d+1)/4 by omega]
    exact ih ((3*d+1)/4) (by omega) _ _
  obtain ⟨t,g⟩ := elige p x 2
  obtain ⟨e,k⟩ := dos (x:=x+3^p*t) (by omega)
  obtain ⟨f,l⟩ := uno (x:=x+d+3^p*t) (by omega)
  apply antes 2 t
  rw [k,l,show iterar 2 (x+d+3^p*t)=iterar 2 (x+3^p*t)+(3*d-1)/4 by omega]
  exact ih ((3*d-1)/4) (by omega) _ _

theorem ambos (p x y : ℕ) : Afin p p x y := by
  rcases le_total x y with a|a
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
    exact positivo _ _ _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  exact permuta (positivo _ _ _)

end CodexBDistancia

#print axioms CodexBDistancia.vecinos
#print axioms CodexBDistancia.ambos

