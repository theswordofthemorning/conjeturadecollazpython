import CodexBSinTabla17
import CodexBCuentaDeVueltas

/- Codex B · Reutilización del cambio de coordenada de R46.
   El segundo tramo, decreciente, también consume bits exactos. -/
namespace CodexBCancelacion17
open CodexBCuentaDeVueltas
open CodexBSegmento31483
open CodexBPararOCambiar
open CodexBDosRectas17 CodexBPrueba31483 CodexBRedDePlazo
variable {k n m : ℕ}

def LA (n : ℕ) := 46075*n+1230
def LB (n : ℕ) := 1909*n+1591
def a (n m : ℕ) := ∃ t, n=39158+131072*t ∧ m=52923+177147*t
def b (n m : ℕ) := ∃ t, n=645+4096*t ∧ m=344+2187*t

theorem datosA : Cambio a LA 131072 177147 := by
  refine ⟨by decide,by decide,fun x=>by rw [LA];omega,?_,?_,?_⟩
  · intro x y h
    rw [LA,LA] at h
    omega
  · intro x
    rw [LA]
    have l := (CodexBIndiceDeVuelta.derecha
      (show CodexBIndiceDeVuelta.Datos 131072 177147 39158 52923 from by constructor <;> decide) x)
    change 131072∣46075*x+1230 ↔ x%131072=39158 at l
    rw [l]
    constructor
    · rintro ⟨_,t,rfl,_⟩
      omega
    intro h
    exact ⟨_,x/131072,by omega,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [LA,LA]
  omega

theorem datosB : Cambio b LB 4096 2187 := by
  refine ⟨by decide,by decide,fun x=>by rw [LB];omega,?_,?_,?_⟩
  · intro x y h
    rw [LB,LB] at h
    omega
  · intro x
    rw [LB]
    have l := (CodexBIndiceDeVuelta.izquierda
      (show CodexBIndiceDeVuelta.Datos 2187 4096 344 645 from by constructor <;> decide) x)
    change 4096∣1909*x+1591 ↔ x%4096=645 at l
    rw [l]
    constructor
    · rintro ⟨_,t,rfl,_⟩
      omega
    intro h
    exact ⟨_,x/4096,by omega,rfl⟩
  rintro _ _ ⟨t,rfl,rfl⟩
  rw [LB,LB]
  omega

theorem misma : tramo k n m ↔ Veces a k n m := by
  constructor
  · intro p
    induction p with
    | cero => exact Eq.refl _
    | mas t _ ih => exact ⟨_,⟨t,rfl,rfl⟩,ih⟩
  induction k generalizing n with
  | zero =>
    rw [Veces]
    rintro rfl
    exact .cero _
  | succ k ih =>
    rw [Veces]
    rintro ⟨_,⟨t,rfl,rfl⟩,g⟩
    exact .mas t (ih g)

theorem vecesA : tramo k n m ↔ 131072^k*LA m=177147^k*LA n :=
  misma.trans (exacta datosA k n m)

theorem vecesB : Veces b k n m ↔ 4096^k*LB m=2187^k*LB n :=
  exacta datosB k n m

theorem cuantasA : (∃ m, tramo k n m) ↔ 2^(17*k)∣LA n := by
  simp only [misma]
  rw [existe datosA,pow_mul]
  rfl

theorem cuantasB : (∃ m, Veces b k n m) ↔ 2^(12*k)∣LB n := by
  rw [existe datosB,pow_mul]
  rfl

theorem finA (h : tramo k n m) : k<LA n := finito datosA (misma.mp h)
theorem finB (h : Veces b k n m) : k<LB n := finito datosB h

theorem baja_real (h : Veces b k n m) :
    grupo 17 (B n) (B m) ∧ 5^k*B m≤3^k*B n := by
  induction k generalizing n with
  | zero =>
    rw [Veces] at h
    subst n
    exact ⟨.refl _,le_rfl⟩
  | succ k ih =>
    rw [Veces] at h
    obtain ⟨_,⟨t,rfl,rfl⟩,g⟩ := h
    obtain ⟨q,r⟩ := ih g
    refine ⟨.trans _ _ _ (.rel _ _ (baja t)) q,?_⟩
    calc
      _ = 5*(5^k*B m) := by rw [pow_succ',mul_assoc]
      _ ≤ 5*(3^k*B (344+2187*t)) := Nat.mul_le_mul_left _ r
      _ = 3^k*(5*B (344+2187*t)) := by ac_rfl
      _ ≤ 3^k*(3*B (645+4096*t)) := Nat.mul_le_mul_left _ (bajo t).le
      _ = _ := by rw [pow_succ 3,mul_assoc]

end CodexBCancelacion17
#print axioms CodexBCancelacion17.vecesA
#print axioms CodexBCancelacion17.vecesB
#print axioms CodexBCancelacion17.cuantasA
#print axioms CodexBCancelacion17.cuantasB
#print axioms CodexBCancelacion17.finA
#print axioms CodexBCancelacion17.finB
#print axioms CodexBCancelacion17.baja_real
