import CodexBUnPlazoMasCorto

/- Codex B · R284. Una cadena de treses alterna B y E.
   La coordenada D transforma los dos enlaces en multiplicaciones
   y divisiones sin resto. Vale también para longitud impar. -/
namespace CodexBLaDistanciaDeLosTres
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U origen avanza concreta)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBCuatroCifrasYElExtremo (cifra)
open CodexBRetornoDeLetras (sitio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x n : ℕ}
set_option maxHeartbeats 1800000

def D (x : ℕ) := (29*x-2*(x%9))/9
def costo (x n : ℕ) := (5*n+(if x%9=2 then 1 else 0))/2
def Racha (x n : ℕ) := ∀ i<n, cifra (U^[i] x)=3

theorem tamano (p : Sitio x) : 0<D x ∧ D x<4*x ∧ 9*D x+2*(x%9)=29*x := by
  unfold Sitio at p
  unfold D
  omega

theorem primera (p : Sitio x) : cifra x=3 ↔ 2^costo x 1 ∣ D x := by
  unfold Sitio at p
  unfold cifra lee costo D
  split_ifs <;> simp [pos] <;> omega

theorem enlaces (p : Sitio x) (g : cifra x=3) :
    (x%9=2 ∧ U x%9=8 ∧ 8*D (U x)=3*D x) ∨
    (x%9=8 ∧ U x%9=2 ∧ 4*D (U x)=D x) := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  rw [cifra,(concreta f k).2.1] at g
  rw [(avanza f k).1]
  cases f <;> simp [tabla,inicio,fin,pos,D] at g ⊢ <;> omega

theorem siguiente (p : Sitio x) (g : cifra x=3) (n : ℕ) :
    2^costo (U x) n ∣ D (U x) ↔ 2^costo x (n+1) ∣ D x := by
  rcases enlaces p g with ⟨a,b,e⟩|⟨a,b,e⟩
  · have t : costo x (n+1)=3+costo (U x) n := by unfold costo;rw [a,b];norm_num;omega
    have r : 2^costo x (n+1) ∣ 3*D x ↔ 2^costo x (n+1) ∣ D x :=
      ((by decide : Nat.Coprime 2 3).pow_left (costo x (n+1))).dvd_mul_left
    rw [←r,←e,t,pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_dvd_mul_iff_left (by decide : 0<8)]
  have t : costo x (n+1)=2+costo (U x) n := by unfold costo;rw [a,b];norm_num;omega
  rw [←e,t,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_dvd_mul_iff_left (by decide : 0<4)]

theorem cadena (p : Sitio x) : Racha x n ↔ 2^costo x n∣D x := by
  induction n generalizing x with
  | zero =>
    have k : costo x 0=0 := by unfold costo;split <;> decide
    rw [k,pow_zero]
    exact ⟨fun _=>one_dvd _,fun _ _ _=>by omega⟩
  | succ n ih =>
    constructor
    · intro h
      have a : cifra x=3 := h 0 (by omega)
      exact (siguiente p a n).mp ((ih (sitio p)).mp (fun i l=>by
        simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)))
    intro h
    have a : cifra x=3 := (primera p).mpr (dvd_trans
      (pow_dvd_pow 2 (show costo x 1≤costo x (n+1) by unfold costo;omega)) h)
    have b := (ih (sitio p)).mpr ((siguiente p a n).mpr h)
    rintro (_|i) l
    · exact a
    rw [Function.iterate_succ_apply]
    exact b i (by omega)

theorem larga (p : Sitio x) (g : Racha x n) : 2^(2*n)<4*x := by
  have a : 2*n≤costo x n := by unfold costo;split <;> omega
  exact lt_of_le_of_lt (Nat.le_of_dvd (tamano p).1 (dvd_trans (pow_dvd_pow 2 a)
    ((cadena p).mp g))) (tamano p).2.1

end CodexBLaDistanciaDeLosTres
#print axioms CodexBLaDistanciaDeLosTres.tamano
#print axioms CodexBLaDistanciaDeLosTres.primera
#print axioms CodexBLaDistanciaDeLosTres.enlaces
#print axioms CodexBLaDistanciaDeLosTres.siguiente
#print axioms CodexBLaDistanciaDeLosTres.cadena
#print axioms CodexBLaDistanciaDeLosTres.larga

