import FrecuenciaEnRuta
import CoberturaCorta

/-!
  Un solo tramo de imitación, la tasa de comienzos y la cobertura
  de la unión sobre cualquier ventana previa al corte de altura.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

theorem historica {g : ℕ} (hh : Baile.Sigue n x g) : CambiosFantasma.Sigue n x g := by
  induction n generalizing x g with
  | zero => trivial
  | succ n ih =>
    rw [Baile.Sigue] at hh
    exact ⟨hh.1,ih hh.2⟩

theorem una (hn : 0<n) (hx : copia n x) : Camaleonas.tramos n x≤1 := by
  obtain ⟨g,hg,hs⟩ := hx
  have hm : g∈Camaleonas.fases :=
    (show ∀ g∈fases, g∈Camaleonas.fases by decide +kernel) g hg
  apply (Camaleonas.precio n x 1).mpr
  refine ⟨[⟨n,g⟩],?_,le_rfl,by simp [CambiosFantasma.pasos],?_⟩
  · simpa [Camaleonas.Valida] using And.intro hn hm
  exact ⟨historica ((sigue ..).mpr hs),trivial⟩

theorem Medido.larga (hx : Medido x) (he : EnCurso x (a+n)) (hc : copia n (iterar a x)) :
    n≤2^38*(rango (rango x)+1) := by
  by_contra! hn
  have hg : 0<n := by omega
  have ho := una hg hc
  have hj : (Camaleonas.tramos n (iterar a x):ℝ)≤1 := by exact_mod_cast ho
  have ht : (2:ℝ)^38*((rango (rango x):ℝ)+1)<n := by exact_mod_cast hn
  have hy : 8*ancho x n≤n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ancho,mul_pow,mul_pow,radio,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hl : 10<n := by omega
  have hr := (abs_le.mp (hx.lee he).1).1
  linarith only [hr,hy,hj,mul_lt_mul_of_pos_left tasaC.2.1 (show (0:ℝ)<n by positivity),
    show (10:ℝ)<n by exact_mod_cast hl]

def Completo (d x : ℕ) :=
  Medido x ∧ Estadistica (copia d) d x ∧ Estadistica (Solape.cubierta d) (2*d-1) x

theorem pocos (hd : 0<d) : Summable (costeQ (fun x => ¬Completo d x)) := by
  simpa only [Completo,not_and_or] using
    Fibras.serie_union medidos (Fibras.serie_union (estadistica hd (repite d))
      (estadistica (by omega) (Solape.periodo hd)))

def cubre (d : ℕ) : ℝ :=
  if d=6 then 1221/2048 else
  if d=7 then 3329/8192 else
  if d=8 then 8117/32768 else Solape.formula d

theorem tasa_cubre (hd : 6≤d) : Baile.tasa (Solape.cubierta d) (2*d-1) = cubre d := by
  by_cases h : d≤8
  · interval_cases d
    · exact Solape.d6
    · exact Solape.d7
    exact Solape.d8
  rw [Solape.desde_nueve (by omega)]
  simp [cubre,show d≠6 by omega,show d≠7 by omega,show d≠8 by omega]

theorem Completo.control (hd : 6≤d) (hs : Completo d x) (he : EnCurso x (a+n)) :
    let z := iterar a x
    |(#(puntos (copia d) (n-(d-1)) z):ℝ)-n*(15/2^d)| ≤ d*ancho x n+((d-1:ℕ):ℝ) ∧
    |(#(Solape.unionReal d n z):ℝ)-n*cubre d| ≤
      ((2*d-1:ℕ):ℝ)*ancho x n+2*((d-1:ℕ):ℝ) := by
  have ha := hs.2.1.terminadas he
  have hb := cubiertas (by omega) hs.2.2 he
  rw [Baile.exacta hd] at ha
  rw [tasa_cubre hd] at hb
  exact ⟨ha,hb⟩

#print axioms historica
#print axioms una
#print axioms Medido.larga
#print axioms pocos
#print axioms tasa_cubre
#print axioms Completo.control
end
end Baile.Ruta
