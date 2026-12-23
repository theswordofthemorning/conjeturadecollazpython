import CodexBTachaVuelta

/- Codex B · Sean cuales sean las dos cantidades de repeticiones
   exigidas, incluso cero, existe una progresión infinita que
   permite exactamente esas cantidades. -/
namespace CodexBPosicionDeVuelta
open CodexBIndiceDeVuelta CodexBFactorDeVuelta
variable {A B u v r m i j t : ℕ}

theorem resto (q : m.Coprime (B-A)) (b : r<m) :
    ∃ c<m, ∀ t, L A B u v t%m=r ↔ t%m=c := by
  have p : 0<m := Nat.zero_lt_of_lt b
  let f : Fin m → Fin m := fun i=>⟨L A B u v i.val%m,Nat.mod_lt _ p⟩
  have eq (t w : ℕ) (h : L A B u v t ≡ L A B u v w [MOD m]) : t ≡ w [MOD m] :=
    Nat.ModEq.cancel_left_of_coprime q (h.add_right_cancel' (A*v-B*u))
  have inj : Function.Injective f := by
    intro x y e
    exact Fin.ext ((eq _ _ (congrArg Fin.val e)).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨w,e⟩ := Finite.surjective_of_injective inj ⟨r,b⟩
  have g : L A B u v w.val%m=r := congrArg Fin.val e
  refine ⟨w.val,w.isLt,fun t=>⟨fun h=>?_,fun h=>?_⟩⟩
  · exact Eq.trans (eq _ _ (h.trans g.symm)) (Nat.mod_eq_of_lt w.isLt)
  have c : t ≡ w.val [MOD m] := Eq.trans h (Nat.mod_eq_of_lt w.isLt).symm
  exact Eq.trans ((c.mul_left (B-A)).add_right (A*v-B*u)) g

theorem al_menos (p : Datos A B u v) (i j : ℕ) :
    ∃ c<A^i*B^j, ∀ t, A^i*B^j∣L A B u v t ↔ t%(A^i*B^j)=c := by
  have a : 0<A := by have := p.dos;omega
  have b : 0<B := by have := p.sube;omega
  have q := unidades p
  obtain ⟨c,m,h⟩ := resto (u:=u) (v:=v) ((q.1.pow_left i).mul_left (q.2.pow_left j))
    (by positivity : 0<A^i*B^j)
  exact ⟨c,m,fun t=>by rw [Nat.dvd_iff_mod_eq_zero,h]⟩

theorem exactas (p : Datos A B u v) (i j : ℕ) :
    ∃ c<A^(i+1)*B^(j+1), ∀ n, ∃ d,
      Factores A B (L A B u v (c+A^(i+1)*B^(j+1)*n)) i j d := by
  have a := p.dos
  have b := p.dos.trans p.sube
  have h : A^i*B^j<A^(i+1)*B^(j+1) :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_right a (by omega))
      (Nat.pow_lt_pow_right b (by omega))
  have q := unidades p
  obtain ⟨c,g,e⟩ := resto (u:=u) (v:=v)
    ((q.1.pow_left _).mul_left (q.2.pow_left _)) h
  refine ⟨c,g,fun n=>?_⟩
  let m := A^(i+1)*B^(j+1)
  let x := c+m*n
  have z : L A B u v x%m=A^i*B^j :=
    (e x).mpr (by unfold x m;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g])
  obtain ⟨k,s⟩ : ∃ k, L A B u v x=A^i*B^j+m*k :=
    ⟨_,by rw [←z,Nat.mod_add_div]⟩
  refine ⟨1+A*B*k,by omega,?_,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a];omega
  · rw [Nat.dvd_iff_mod_eq_zero,mul_comm A,mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt b];omega
  change L A B u v x=_
  rw [s]
  unfold m
  rw [pow_succ,pow_succ B]
  ring

end CodexBPosicionDeVuelta
#print axioms CodexBPosicionDeVuelta.resto
#print axioms CodexBPosicionDeVuelta.al_menos
#print axioms CodexBPosicionDeVuelta.exactas
