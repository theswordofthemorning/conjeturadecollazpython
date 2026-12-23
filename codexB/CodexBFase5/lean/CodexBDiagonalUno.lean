import CodexBDiagonal

/- Codex B · Una versión de la diagonal que sólo consulta números
   que llegan a 1. El exponente es el primero que da la congruencia
   y un incremento estrictamente positivo. -/
namespace CodexBDiagonalUno
open Filter Salidas Reinicios CodexBEntorno CodexBFila CodexBEntrada CodexBRecorrido
open CodexBDiagonal CodexBDicotomia CodexBLeyVuelta CodexBPredecesores
variable {x i n : ℕ}

def Cond (x n i : ℕ) :=
  ∃ t : ℕ, 0<t ∧ 2^i=iterar (n+1) x+3^(peso (n+1) x+(n+1))*t

theorem hay (p : Admite x) (n : ℕ) : ∃ i, Cond x n i := by
  obtain ⟨i,t,w,h⟩ := CodexBProgresionesL.grande (CodexBVisita.trito p.1 n)
    (by decide : 1%3≠0) (peso (n+1) x+(n+1)) 0
  exact ⟨i,t,w,by simpa using h⟩

open Classical in
noncomputable def exp (p : Admite x) (n : ℕ) := Nat.find (hay p n)

open Classical in
theorem primero (p : Admite x) (n : ℕ) :
    Cond x n (exp p n) ∧ ∀ j<exp p n, ¬Cond x n j :=
  ⟨Nat.find_spec (hay p n),fun _ t=>Nat.find_min (hay p n) t⟩

noncomputable def t (p : Admite x) (n : ℕ) := (primero p n).1.choose
noncomputable def d (p : Admite x) (n : ℕ) := 6^(n+1)*t p n

theorem base (p : Admite x) : Copias (d p) := by
  intro n
  have w : 0<t p n := (primero p n).1.choose_spec.1
  exact ⟨Nat.mul_pos (by positivity) w,
    dvd_mul_of_dvd_left (pow_dvd_pow 6 (by omega : n≤n+1)) _⟩

theorem llega (p : Admite x) (n : ℕ) : iterar (n+1+exp p n) (x+d p n)=1 := by
  have h : 2^exp p n=iterar (n+1) x+3^(peso (n+1) x+(n+1))*t p n :=
    (primero p n).1.choose_spec.2
  rw [d,show 6=(2:ℕ)*3 by decide,mul_pow,sumar,mul_assoc,(alzar _ _ _).1,
    ←mul_assoc (3^_),←pow_add,←h]
  simpa using CodexBPasoTernario.baja (exp p n) 1

theorem finita (p : Admite x) (n : ℕ) :
    Admite (x+d p n) ∧ ∃ j, Periodo (x+d p n) j := by
  have r : Repite (x+d p n) := ⟨_,1,by rw [llega p n];rfl⟩
  have u := (CodexBEntornoZona.admite6 x (d p n)
    (dvd_mul_of_dvd_left (dvd_pow_self 6 (by omega : n+1≠0)) _)).mpr p
  have g : Vuelve (x+d p n) := by
    by_contra f
    obtain ⟨m,h,j,q⟩ := CodexBRayo.arranque u f
    have v := (pasos (CodexBPrimerExceso.admisible (h m le_rfl)) j).2
    rw [q] at v
    exact (CodexBEntrada.fuga.mpr (CodexBPermanencia.escapa h)) ((clase v).mpr r)
  exact ⟨u,CodexBPeriodoLocal.entero g⟩

noncomputable def periodo (p : Admite x) (n : ℕ) := (finita p n).2.choose

theorem exacto (p : Admite x) (n : ℕ) : Periodo (x+d p n) (periodo p n) :=
  (finita p n).2.choose_spec

theorem identifica (p : Admite x) :
    Diverge x ↔ ∀ N, ∃ k, ∀ n≥k, N<periodo p n := by
  constructor
  · intro r N
    obtain ⟨k,g⟩ := lectura (base p) (r N)
    exact ⟨k,fun n l=>lt_of_not_ge (fun h=>g n l _ (exacto p n).1 h (exacto p n).2.1)⟩
  intro u
  apply (CodexBDicotomia.largo p).mpr
  intro g
  obtain ⟨j,k,_,w⟩ := CodexBDiagonal.acotado p g (base p)
  obtain ⟨m,l⟩ := u j
  exact (l (m+k) (by omega)).ne (CodexBPeriodoLocal.unico
    (w (m+k) (by omega)).1 (exacto p _))

theorem criterio : (∃ x, 0<x ∧ ¬Repite x) ↔
    ∃ x, ∃ p : Admite x, ∀ N, ∃ k, ∀ n≥k, N<periodo p n := by
  rw [CodexBDicotomia.fuga]
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨x,p,(identifica p).mp h⟩
  rintro ⟨x,p,h⟩
  exact ⟨x,p,(identifica p).mpr h⟩

end CodexBDiagonalUno

#print axioms CodexBDiagonalUno.primero
#print axioms CodexBDiagonalUno.llega
#print axioms CodexBDiagonalUno.finita
#print axioms CodexBDiagonalUno.identifica
#print axioms CodexBDiagonalUno.criterio
