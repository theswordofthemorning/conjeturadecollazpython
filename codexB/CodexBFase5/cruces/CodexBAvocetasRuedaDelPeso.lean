import CodexBAvocetasNueveYDiez

/- Codex B · R718 · Avocetas. Módulo cualquier entero positivo m hasta 3^n, las potencias de tres son periódicas desde el exponente n con período a lo sumo m. -/
namespace CodexBAvocetasRuedaDelPeso
variable {m n b u v : ℕ}

def Periodo (m n p : ℕ) :=
  0<p ∧ p≤m ∧ ∀ w≥n, 3^w ≡ 3^(w+p) [MOD m]

theorem rueda (t : 0<m) (g : m≤3^n) : ∃ p, Periodo m n p := by
  induction n generalizing m with
  | zero =>
    have e : m=1 := by omega
    subst m
    exact ⟨1,by decide,le_rfl,fun _ _=>by unfold Nat.ModEq;omega⟩
  | succ n ih =>
    by_cases z : 3 ∣ m
    · obtain ⟨r,rfl⟩ := z
      rw [pow_succ'] at g
      obtain ⟨p,v,b,f⟩ := ih (m:=r) (by omega) (by omega)
      refine ⟨p,v,by omega,fun w a=>?_⟩
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤w by omega)
      have u := (f s (by omega)).mul_left' 3
      rwa [pow_add _ 1 s,pow_one,add_assoc,pow_add _ 1 (s+p),pow_one]
    have c := (Nat.prime_three.coprime_iff_not_dvd.mpr z)
    refine ⟨m.totient,Nat.totient_pos.mpr t,Nat.totient_le _,fun w _=>?_⟩
    have f := (Nat.ModEq.pow_totient c).symm.mul_left (3^w)
    rw [mul_one,←pow_add] at f
    exact f

theorem vueltas {p : ℕ} (h : Periodo m n p) (l : n≤u) (t : ℕ) :
    3^u ≡ 3^(u+p*t) [MOD m] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact ih.trans (h.2.2 _ (by omega))

theorem recorta (t : 0<m) (g : m≤3^n) (z : n≤b) (l : b≤u) :
    ∃ v, b≤v ∧ v<b+m ∧ 3^u ≡ 3^v [MOD m] := by
  obtain ⟨p,h⟩ := rueda t g
  let v := b+(u-b)%p
  have a := Nat.mod_lt (u-b) h.1
  have r := h.2.1
  have e : u=v+p*((u-b)/p) := by
    have f := Nat.mod_add_div (u-b) p
    unfold v
    omega
  refine ⟨v,by unfold v;omega,by unfold v;omega,?_⟩
  conv_lhs => rw [e]
  exact (vueltas h (by unfold v;omega) _).symm

end CodexBAvocetasRuedaDelPeso
#print axioms CodexBAvocetasRuedaDelPeso.rueda
#print axioms CodexBAvocetasRuedaDelPeso.vueltas
#print axioms CodexBAvocetasRuedaDelPeso.recorta
