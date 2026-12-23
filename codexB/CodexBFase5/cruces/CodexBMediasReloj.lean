import CodexBDensidadGao
import CodexBEscalasPeriodo

/- Codex B · Cómo actúan los factores 2 y 3 sobre los promedios de
   indicadores con reloj periódico. No se supone que tengan límite. -/
namespace CodexBMediasReloj
open CodexBMediaProgresion CodexBDensidadGao CodexBEscalasProximas
open CodexBPromedioSigno (media)
noncomputable section
variable {F : ℕ → ℕ → ℝ} {c m a b : ℕ} {f : ℕ → ℝ}

def Periodo (m : ℕ) (F : ℕ → ℕ → ℝ) := ∀ i, F (i+m)=F i
def Fija (f : ℕ → ℝ) (a : ℕ) := Proximas (fun n=>f (a*n)) f

theorem dos (h : Reloj c F) (i : ℕ) :
    Proximas (fun n=>media (F i) (2*n)) (media (F (i+1))) := by
  simpa only [Nat.add_zero,doble h] using
    CodexBMediaProgresion.junta (regular h i) (by decide : 0<2) 0

theorem sucesor (h : Reloj c F) (i : ℕ) :
    Proximas (fun n=>media (F (i+1+c)) (3*n)) (media (F (i+1))) := by
  have a := CodexBMediaProgresion.junta (regular h (i+c+1)) (by decide : 0<3) 2
  have b := CodexBMediaProgresion.junta (regular h i) (by decide : 0<2) 1
  simp only [impar h] at b
  rw [show i+1+c=i+c+1 by omega]
  exact a.trans (b.sim.trans (dos h i))

theorem tres (h : Reloj c F) (l : 0<m) (p : Periodo m F) (i : ℕ) :
    Proximas (fun n=>media (F (i+c)) (3*n)) (media (F i)) := by
  have t := sucesor h (i+m-1)
  rw [show i+m-1+1=i+m by omega,show i+m+c=i+c+m by omega,p,p] at t
  exact t

theorem dobla (h : Reloj c F) (i j : ℕ) :
    Proximas (fun n=>media (F i) (2^j*n)) (media (F (i+j))) := by
  induction j generalizing i with
  | zero => simpa using Proximas.refl (media (F i))
  | succ j ih =>
    have t := (dos h i).escala (by positivity : 0<(2:ℕ)^j)
    rw [pow_succ',show i+j.succ=i+1+j by omega]
    simp only [Nat.mul_assoc]
    exact t.trans (ih (i+1))

theorem triplica (h : Reloj c F) (l : 0<m) (p : Periodo m F) (i j : ℕ) :
    Proximas (fun n=>media (F (i+c*j)) (3^j*n)) (media (F i)) := by
  induction j with
  | zero => simpa using Proximas.refl (media (F i))
  | succ j ih =>
    have t := (tres h l p (i+c*j)).escala (by positivity : 0<(3:ℕ)^j)
    rw [pow_succ',Nat.mul_succ,←add_assoc]
    simp only [Nat.mul_assoc]
    exact t.trans ih

theorem periodicidad (p : Periodo m F) (i j : ℕ) : F (i+j*m)=F i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,←add_assoc,p,ih]

theorem producto (s : Fija f a) (t : Fija f b) (v : 0<b) : Fija f (a*b) := by
  unfold Fija at *
  simp only [Nat.mul_assoc]
  exact (s.escala v).trans t

theorem potencia (s : Fija f a) (l : 0<a) (i : ℕ) : Fija f (a^i) := by
  induction i with
  | zero => simpa [Fija] using Proximas.refl f
  | succ i ih => rw [pow_succ];exact producto ih s l

theorem escala (h : Reloj c F) (l : 0<m) (p : Periodo m F) (s : Escala a) (i : ℕ) :
    Fija (media (F i)) (a^m) := by
  obtain ⟨j,k,rfl⟩ := s
  have u : Fija (media (F i)) (2^m) := by
    have z := dobla h i m
    rw [p] at z
    exact z
  have t : Fija (media (F i)) (3^m) := by
    have z := triplica h l p i m
    rw [periodicidad p i c] at z
    exact z
  rw [mul_pow,←pow_mul,←pow_mul,show (4:ℕ)=2^2 by decide,←pow_mul,
    Nat.mul_comm j m,Nat.mul_comm k m,show 2*(m*k)=m*(2*k) by ring,pow_mul,pow_mul]
  exact producto (CodexBMediasReloj.potencia t (by positivity) j)
    (CodexBMediasReloj.potencia u (by positivity) (2*k)) (by positivity)

end
end CodexBMediasReloj
#print axioms CodexBMediasReloj.dos
#print axioms CodexBMediasReloj.tres
#print axioms CodexBMediasReloj.escala
