import CodexBCentroFuga
import CodexBMayorParte

/- Codex B · Al fijar un centro y un plazo, las entradas en todos los
   máximos de ese tramo tienen un límite de longitud común. -/
namespace CodexBEntornoZona
open Filter Salidas Reinicios CodexBEntorno CodexBLlegadaAcotada CodexBPotencialCaja
open CodexBFila CodexBCertificadoLocal CodexBArbolCima CodexBPrimerExceso
variable {x y b H K i j : ℕ}

theorem admite6 (x d : ℕ) (e : 6∣d) : Admite (x+d) ↔ Admite x := by
  obtain ⟨r,rfl⟩ := e
  unfold Admite
  omega

theorem adm (p : Admite x) : ∀ᶠ d in cerca, Admite (x+d) :=
  (precision 1).mono (fun d e=>(admite6 x d e).mpr p)

theorem mantiene_peso (x j : ℕ) :
    ∀ᶠ d in cerca, Reinicios.peso j (x+d)=Reinicios.peso j x := by
  refine (dos j).divide.mono ?_
  rintro d ⟨q,rfl⟩
  exact (alzar _ _ _).2

theorem llegada (p : 0<x) (i : ℕ) :
    ∃ H, 0<H ∧ ∀ᶠ d in cerca, ∀ b, iterar i (x+d)=b+1 → Corto b H := by
  let a := iterar i x
  let C := a+1
  let m := tritos a C
  refine ⟨reloj a C,by unfold reloj C;omega,?_⟩
  refine ((dos i).divide.and ((cociente (dos i)).eventually
    ((alto 0).and (tres m).divide))).mono ?_
  rintro d ⟨w,t,l⟩ b e y _ _ j u r
  let q := d/2^i
  have v : 0<q := t
  let D := 3^Reinicios.peso i x*q
  have z : 0<D := by unfold D;positivity
  have f : a+D=b+1 := by
    rw [show d=2^i*q from (Nat.mul_div_cancel' w).symm,(alzar _ _ _).1] at e
    exact e
  have s : b+1≤C*D := by
    unfold C
    rw [add_mul,one_mul,←f]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ z) _
  have g : Dentro (b+1) j y := by
    intro k h
    rcases h.eq_or_lt with h|h
    · rw [h,u]
    exact (r k h).trans (by omega)
  exact (corta (a:=a) (BasesPadres.positivo _ _ p) z s (u.trans f.symm) g
    (dvd_mul_of_dvd_right l _)).1

theorem mayor (c : Corto b H) (e : H≤K) : Corto b K :=
  fun y u q i r h=>(c y u q i r h).trans_le e

theorem prefijo (p : 0<x) (K : ℕ) :
    ∃ H, 0<H ∧ ∀ᶠ d in cerca, ∀ i≤K, ∀ b, iterar i (x+d)=b+1 → Corto b H := by
  induction K with
  | zero =>
    obtain ⟨H,u,w⟩ := llegada p 0
    exact ⟨H,u,w.mono (fun d h i l=>by rw [show i=0 by omega];exact h)⟩
  | succ K ih =>
    obtain ⟨H,u,w⟩ := ih
    obtain ⟨J,m,g⟩ := llegada p (K+1)
    refine ⟨H+J,by omega,(w.and g).mono ?_⟩
    rintro d ⟨r,t⟩ i l b e
    rcases l.eq_or_lt with o|o
    · subst i
      exact mayor (t b e) (by omega)
    exact mayor (r i (by omega) b e) (by omega)

theorem abajo (h : 0<H) (g : Corto b H) (w : 2^H*x<b+1) (y : ℕ)
    (a : Zona b y) : x<y := by
  obtain ⟨i,e,r⟩ := hasta a
  have u := menos h g (show Llega b i y from ⟨e,r⟩)
  have l := CodexBReservaCaja.cota y i
  rw [e] at l
  exact Nat.lt_of_mul_lt_mul_left
    ((w.trans_le l).trans_le (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) u.le)))

end CodexBEntornoZona

#print axioms CodexBEntornoZona.llegada
#print axioms CodexBEntornoZona.prefijo
#print axioms CodexBEntornoZona.abajo
