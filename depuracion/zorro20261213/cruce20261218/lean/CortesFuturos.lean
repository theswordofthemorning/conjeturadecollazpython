import CuentasFuturas

/-!
  Umbrales finitos para los precios de las fugas de Banthia.
  La versión por progresión también admite fechas por origen.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}

def totalAP (M a N : ℕ) (V : ℕ → ℕ) := ∑ i∈range N, observed (M*i+a) (V i)
def Listo (D M a N : ℕ) :=
  inicio D ≤ N ∧ Hasta (ℓ (D+1)+2) (precio D) N M a

theorem Listo.mono (hs : Listo D M a N) (h : b≤D) : Listo b M a N :=
  ⟨(Nat.mul_le_mul_left _ h).trans hs.1, hs.2.mono
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.succ_le_succ h)) 2)
    (Nat.mul_le_mul_left _ h)⟩

theorem muestras_ap (datos : Datos) (hs : ∀ b∈S, Bottom b ∧ b≤D)
    (hn : Listo D M a N) (V : ℕ → ℕ) :
    N*S.card ≤ 2^424739*totalAP M a N V := by
  apply cuenta S (range N) (fun i => M*i+a) V
  intro b hb
  obtain ⟨h1,h2⟩ := hs _ hb
  have h := hn.mono h2
  have hp := progresion datos h1 h.1 h.2
  rw [precio,←Nat.mul_assoc 2,←pow_succ'] at hp
  exact hp

theorem muestras_banda (datos : Datos) (hs : ∀ b∈S, Bottom b ∧ b≤D)
    (hn : inicio D≤N) (V : ℕ → ℕ) :
    N*S.card ≤ 2^424738*∑ i∈band N, observed i (V i) := by
  apply cuenta S (band N) id V
  intro b hb
  obtain ⟨h1,h2⟩ := hs _ hb
  exact banda datos h1 ((Nat.mul_le_mul_left _ h2).trans hn)

theorem cuenta_minima (datos : Datos) (hs : ∀ b∈S, Bottom b ∧ b≤D)
    (hn : inicio D≤N) (T : ℕ) :
    N*S.card ≤ 2^424738*totalMin N T :=
  muestras_banda datos hs hn (fun _ => T)

theorem fuga (datos : Datos) (h : Separate S B) (hu : ∀ b∈U, Bottom b ∧ b≤B)
    (k : ℕ) (hn : inicio (B*2^k)≤N) (T : ℕ) :
    N * (U.card + k*S.card) ≤ 2^424738*totalMin N T := by
  obtain ⟨A,hA,hc⟩ := h.marks hu k
  rw [←hc]
  exact cuenta_minima datos hA hn T

theorem fuga_ap (datos : Datos) (h : Separate S B) (hu : ∀ b∈U, Bottom b ∧ b≤B)
    (k : ℕ) (hn : Listo (B*2^k) M a N) (V : ℕ → ℕ) :
    N * (U.card + k*S.card) ≤ 2^424739*totalAP M a N V := by
  obtain ⟨A,hA,hc⟩ := h.marks hu k
  rw [←hc]
  exact muestras_ap datos hA hn V

#print axioms Listo.mono
#print axioms muestras_ap
#print axioms muestras_banda
#print axioms cuenta_minima
#print axioms fuga
#print axioms fuga_ap
end
end Futuro
