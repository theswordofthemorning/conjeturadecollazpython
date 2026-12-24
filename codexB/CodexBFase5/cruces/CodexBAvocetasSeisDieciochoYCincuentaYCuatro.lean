import CodexBAvocetasIndiceDeLaTerceraFamilia

/- Codex B · R800 · Avocetas. Las tres longitudes de tandas se reducen de manera independiente. La equivalencia no requiere una cota sobre la profundidad. -/
namespace CodexBAvocetasSeisDieciochoYCincuentaYCuatro
open CodexBAvocetasLasTresTandasDePares (tiempo)
open CodexBAvocetasIndiceDeLaTerceraFamilia
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

theorem conserva {x y z k : ℕ} (e : z ≡ 2^k*x [MOD 81]) :
    z%81=(2^k*y)%81 ↔ x%81=y%81 := by
  have h : Nat.Coprime 81 (2^k) := Nat.Coprime.pow_right k (by decide)
  exact ⟨fun t=>Nat.ModEq.cancel_left_of_coprime h (e.symm.trans t),
    fun t=>e.trans (Nat.ModEq.mul_left _ t)⟩

theorem seis (a b c : ℕ) : Activa (a+6) b c ↔ Activa a b c := by
  have h : izquierda (a+6) b ≡ 2^6*izquierda a b [MOD 81] := by
    unfold Nat.ModEq izquierda
    rw [show 2^(a+6+1+b)=2^6*2^(a+1+b) by ring,pow_add _ a 6]
    omega
  have r : derecha (a+6) b c=2^6*derecha a b c := by unfold derecha tiempo;ring
  rw [Activa,Activa,r]
  exact conserva h

theorem dieciocho (a b c : ℕ) : Activa a (b+18) c ↔ Activa a b c := by
  have h : izquierda a (b+18) ≡ 2^18*izquierda a b [MOD 81] := by
    unfold Nat.ModEq izquierda
    rw [show 2^(a+1+(b+18))=2^18*2^(a+1+b) by ring]
    omega
  have r : derecha a (b+18) c=2^18*derecha a b c := by unfold derecha tiempo;ring
  rw [Activa,Activa,r]
  exact conserva h

theorem final (a b c : ℕ) : Activa a b (c+54) ↔ Activa a b c := by
  have r : derecha a b (c+54)=2^54*derecha a b c := by unfold derecha tiempo;ring
  rw [Activa,Activa,r]
  have h : 2^54*derecha a b c ≡ 1*derecha a b c [MOD 81] :=
    Nat.ModEq.mul_right _ (by decide : 2^54 ≡ 1 [MOD 81])
  rw [one_mul] at h
  unfold Nat.ModEq at h
  rw [h]

theorem reduce (P : ℕ → Prop) (k : ℕ) (h : ∀ a, P (a+k) ↔ P a) (x : ℕ) :
    P x ↔ P (x%k) := by
  have e (r t : ℕ) : P (r+k*t) ↔ P r := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,←add_assoc,h,ih]
  simpa only [Nat.mod_add_div] using e (x%k) (x/k)

theorem residuos (a b c : ℕ) : Activa a b c ↔ Activa (a%6) (b%18) (c%54) := by
  rw [reduce (fun i=>Activa i b c) 6 (fun i=>seis i b c) a,
    reduce (fun i=>Activa (a%6) i c) 18 (fun i=>dieciocho _ i c) b,
    reduce (fun i=>Activa (a%6) (b%18) i) 54 (final _ _) c]

end CodexBAvocetasSeisDieciochoYCincuentaYCuatro
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.conserva
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.seis
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.dieciocho
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.final
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.reduce
#print axioms CodexBAvocetasSeisDieciochoYCincuentaYCuatro.residuos
