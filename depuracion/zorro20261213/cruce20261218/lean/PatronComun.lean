import ReiniciaVentana
import TasaCamaleonas
import ImitacionLarga

/-!
  Lo observado en una ventana escogida después del recorrido. Medimos
  impares, mínimo de tramos del diccionario y copia más larga. La tasa
  de tramos incluye el precio de reiniciar el lector al abrir la ventana.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def impares : Juego Unit where
  paso := T
  libre := tiene_bits
  mueve _ _ := ()
  gana _ b := (b:ℝ)-1/2
  centra _ := by norm_num
  limita _ := by norm_num

theorem peso (n x : ℕ) :
    impares.saldo () n x = (Reinicios.peso n x:ℝ) - (n:ℝ)/2 := by
  induction n generalizing x with
  | zero => simp [Juego.saldo,Reinicios.peso]
  | succ n ih =>
    rw [Juego.saldo,Reinicios.peso]
    change ((x%2:ℕ):ℝ)-1/2 + impares.saldo () n (T x)=_
    rw [ih]
    push_cast
    ring

def Patron (k x : ℕ) :=
  ¬(lector.malaVentana 0 k x ∨ impares.malaVentana () k x ∨ largos (longitud k) k x)

theorem patron (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x => ¬Patron (plazo m x) (c+w*x))) := by
  simp only [Patron,not_not]
  exact serie_union (lector.serie 0 hw c hm) (serie_union
    (impares.serie () hw c hm) (sin_largas hw c hm))

theorem fallo (k : ℕ) :
    mediaB k (marca (fun x => ¬Patron k x)) ≤ 6*(1/((k:ℝ)+1)^2) := by
  let f := marca (lector.malaVentana 0 k)
  let g := marca (impares.malaVentana () k)
  let h := marca (largos (longitud k) k)
  have hi (P : ℕ → Prop) (x : ℕ) : 0≤marca P x := by unfold marca; split <;> norm_num
  have he (x : ℕ) (hx : ¬Patron k x) : 1 ≤ f x+(g x+h x) := by
    rcases not_not.mp hx with hx|hx|hx
    · rw [show f x=1 by simp [f,marca,hx]]
      exact le_add_of_nonneg_right (add_nonneg (hi _ _) (hi _ _))
    · rw [show g x=1 by simp [g,marca,hx]]
      exact le_trans (le_add_of_nonneg_right (hi _ _)) (le_add_of_nonneg_left (hi _ _))
    rw [show h x=1 by simp [h,marca,hx]]
    exact le_trans (le_add_of_nonneg_left (hi _ _)) (le_add_of_nonneg_left (hi _ _))
  apply le_trans (cobrar (fun x => add_nonneg (hi _ _) (add_nonneg (hi _ _) (hi _ _))) he k)
  have ht : mediaB k (fun x => f x+(g x+h x))=mediaB k f+(mediaB k g+mediaB k h) := by
    simp only [mediaB,sum_add_distrib,add_div]
  rw [ht]
  exact (add_le_add (lector.todas 0 k).2
    (add_le_add (impares.todas () k).2 (largas_log k).2)).trans_eq (by ring)

theorem Patron.ventanas (h : Patron k x) (hn : 0<n) (ht : i+n≤k) :
    let z := iterar i x
    |(Reinicios.peso n z:ℝ)-(n:ℝ)/2| < margen k n ∧
    n*mediaC - margen k n < (Camaleonas.tramos n z:ℝ) ∧
    (Camaleonas.tramos n z:ℝ) < n*mediaC + margen k n + 1 ∧
    (copia n z → n<longitud k) := by
  obtain ⟨hf,hg,hh⟩ := show ¬lector.malaVentana 0 k x ∧ ¬impares.malaVentana () k x ∧
      ¬largos (longitud k) k x by simpa only [Patron,not_or] using h
  have ht1 := impares.dentro hg hn ht
  rw [peso] at ht1
  obtain ⟨ha,hb⟩ := abs_lt.mp (lector.dentro hf hn ht)
  obtain ⟨hc,hd⟩ := saldoC n (iterar i x)
  exact ⟨ht1,by linarith only [ha,hc],by linarith only [hb,hd],longitud_tramo hh ht⟩

#print axioms peso
#print axioms patron
#print axioms fallo
#print axioms Patron.ventanas
end
end Baile
