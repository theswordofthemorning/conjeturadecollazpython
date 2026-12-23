import CodexBAlcanceLigero

/- Codex B · Una ruta termina con un 1 de guarda. El bit bajo 0
   pide el predecesor par. El 1 pide el impar y consume un trito.
   La bifurcación en tres exige cubrir TODOS los levantamientos. -/
namespace CodexBRutasDeRelevo
open CodexBSemillaLigera (M)
open CodexBRondasDeRelevo (fila)
open CodexBPuestoLigero (puesto par impar)

def modulo : ℕ → ℕ
| 0 => M
| h+1 => 3*modulo h

def excepcion (z : ℕ) := z%282429536481=87377889166

inductive Ruta
| final (p : ℕ)
| divide (a b c : Ruta)
deriving Lean.ToExpr

def camino : ℕ → ℕ → ℕ → ℕ → Bool
| 0,_,r,p => p==1 && (fila 0).testBit (r%M)
| d+1,h,r,p =>
  if p=1 then (fila (d+1)).testBit (r%M) else
  if p%2=0 then camino d h (2*r) (p/2) else
  match h with
  | 0 => false
  | t+1 => r%3==2 && camino d t ((2*r-1)/3) (p/2)

def valida (h r : ℕ) : Ruta → Bool
| .final p => if p=0 then h==8 && r==87377889166 else camino 28 h r p
| .divide a b c =>
  valida (h+1) r a && valida (h+1) (r+modulo h) b && valida (h+1) (r+2*modulo h) c

attribute [local irreducible] fila
variable {r z n p d h : ℕ}

theorem base : M∣modulo h := by
  induction h with
  | zero => exact dvd_refl _
  | succ h ih => exact dvd_mul_of_dvd_right ih _

theorem tercio (a : z ≡ r [MOD 3*n]) (l : r%3=2) :
    z%3=2 ∧ (2*z-1)/3 ≡ (2*r-1)/3 [MOD n] := by
  have v : z%3=r%3 := a.of_dvd (dvd_mul_right _ _)
  have g : (2*z-1)+1 ≡ (2*r-1)+1 [MOD 3*n] := by
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact a.mul_left 2
  refine ⟨by omega,Nat.ModEq.mul_left_cancel' (show (3:ℕ)≠0 by decide) ?_⟩
  rw [show 3*((2*z-1)/3)=2*z-1 by omega,show 3*((2*r-1)/3)=2*r-1 by omega]
  exact g.add_right_cancel' 1

theorem recorre (a : z ≡ r [MOD modulo h]) (l : d≤28) (c : camino d h r p=true) :
    puesto d z := by
  induction d generalizing h r p z with
  | zero =>
    rw [camino,Bool.and_eq_true] at c
    exact CodexBAlcanceLigero.visita l (by rw [show z%M=r%M from a.of_dvd base];exact c.2)
  | succ d ih =>
    rw [camino.eq_def] at c
    dsimp only at c
    split at c
    · exact CodexBAlcanceLigero.visita l (by rw [show z%M=r%M from a.of_dvd base];exact c)
    split at c
    · exact par (ih (a.mul_left 2) (by omega) c)
    cases h with
    | zero => contradiction
    | succ t =>
      change (r%3==2 && camino d t ((2*r-1)/3) (p/2))=true at c
      rw [Bool.and_eq_true,beq_iff_eq] at c
      obtain ⟨u,v⟩ := tercio a c.1
      exact impar u (ih v (by omega) c.2)

theorem tres (l : r<n) (a : z ≡ r [MOD n]) :
    z ≡ r [MOD 3*n] ∨ z ≡ r+n [MOD 3*n] ∨ z ≡ r+2*n [MOD 3*n] := by
  let t := z%(3*n)
  have b : t<3*n := Nat.mod_lt _ (by omega)
  have g : t%n=r := (Nat.mod_mul_left_mod _ _ _).trans (Eq.trans a (Nat.mod_eq_of_lt l))
  have u := Nat.mod_add_div t n
  rw [g] at u
  have v : t/n<3 := (Nat.div_lt_iff_lt_mul (by omega : 0<n)).mpr b
  have := Nat.zero_le (t/n)
  change t=r%(3*n) ∨ t=(r+n)%(3*n) ∨ t=(r+2*n)%(3*n)
  rw [Nat.mod_eq_of_lt (by omega : r<3*n),Nat.mod_eq_of_lt (by omega : r+n<3*n),
    Nat.mod_eq_of_lt (by omega : r+2*n<3*n)]
  rcases (show t/n=0 ∨ t/n=1 ∨ t/n=2 by omega) with e|e|e <;> rw [e] at u <;> omega

theorem cubre {u : Ruta} (l : r<modulo h) (a : z ≡ r [MOD modulo h])
    (c : valida h r u=true) : puesto 28 z ∨ excepcion z := by
  induction u generalizing h r with
  | final p =>
    rw [valida] at c
    split at c
    · rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at c
      rw [c.1,c.2] at a
      exact Or.inr (Eq.trans a (by decide : 87377889166%282429536481=87377889166))
    exact Or.inl (recorre a le_rfl c)
  | divide x y w ih jh kh =>
    rw [valida,Bool.and_eq_true,Bool.and_eq_true] at c
    rcases tres l a with b|b|b
    · exact ih (h:=h+1) (r:=r) (by rw [modulo];omega) b c.1.1
    · exact jh (h:=h+1) (r:=r+modulo h) (by rw [modulo];omega) b c.1.2
    exact kh (h:=h+1) (r:=r+2*modulo h) (by rw [modulo];omega) b c.2

end CodexBRutasDeRelevo
#print axioms CodexBRutasDeRelevo.recorre
#print axioms CodexBRutasDeRelevo.cubre
