/- Un intervalo indicado por (u,l) cubre las entradas u,...,u+l-1.
   En una cubierta de ancho común basta especificar los inicios. -/
import MuestraSeparada
import PendienteLibre
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {n x y b r L C : ℕ} {I : Finset ℕ}

def Cubre (p : ℕ → Prop) (n L : ℕ) (I : Finset ℕ) : Prop :=
  ∀ t, t<n → p t → ∃ u ∈ I, u≤t ∧ t<u+L

def Variables (p : ℕ → Prop) (n : ℕ) (J : Finset (ℕ × ℕ)) : Prop :=
  ∀ t, t<n → p t → ∃ u ∈ J, u.1≤t ∧ t<u.1+u.2

/-- Consecuencia escrita del teorema de Schlickewei. -/
def Concentracion : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ {n b x y : ℕ} {J : Finset (ℕ × ℕ)},
    0<x → 0<y → x<2^b → y<2^b → iterar n x≠iterar n y →
    16*b≤n → J.card≤r → 32*(∑ u ∈ J, u.2)≤n →
    Variables (Distinta x y) n J → n<K*(desacuerdos n x y+1)

theorem cuenta (hc : Cubre (Distinta x y) n L I) :
    desacuerdos n x y ≤ I.card*L := by
  classical
  let s := (range n).filter fun t => iterar t x%2≠iterar t y%2
  have hs : s.card=desacuerdos n x y := by
    rw [cantidad_desacuerdos]; simp [s,card_filter,ite_not]
  rw [←hs]
  let f : ℕ → Finset ℕ := fun u => Ico u (u+L)
  have hv : s⊆I.biUnion f := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    obtain ⟨u,hu,he⟩ := hc t (mem_range.mp ha) hb
    exact mem_biUnion.mpr ⟨u,hu,mem_Ico.mpr he⟩
  refine (card_le_card hv).trans (card_biUnion_le.trans ?_)
  simp [f]

def PrefijoAncho (r C : ℕ) : Prop :=
  ∀ {n b x y L : ℕ} {I : Finset ℕ}, 0<x → 0<y → x<2^b → y<2^b →
    iterar n x≠iterar n y → 0<L → I.card≤r → Cubre (Distinta x y) n L I →
    n+L<16*(b+C*L)

theorem prefijo (h : Concentracion) (r : ℕ) :
    ∃ C : ℕ, 1≤C ∧ PrefijoAncho r C := by
  obtain ⟨K,hK⟩ := h r
  refine ⟨(32+K)*(r+1)+1,by omega,?_⟩
  intro n b x y L I hx hy hb hh hn hL hr hc
  by_contra! ht
  rw [add_mul,one_mul,mul_assoc (32+K)] at ht
  have h1 : 16*b≤n := by omega
  have h2 : (32+K)*((r+1)*L)≤n := by omega
  rw [add_mul] at h2
  let J := I.image (fun u => (u,L))
  have hj : J.card≤r := card_image_le.trans hr
  have hv : Variables (Distinta x y) n J := by
    intro t hu hw
    obtain ⟨u,hi,he⟩ := hc t hu hw
    exact ⟨(u,L),mem_image_of_mem _ hi,he⟩
  have hd : ∑ u ∈ J, u.2=J.card*L := by
    have hq : ∀ u ∈ J, u.2=L := by
      intro u hu
      obtain ⟨_,_,rfl⟩ := mem_image.mp hu
      rfl
    rw [sum_congr rfl hq,sum_const,smul_eq_mul]
  have hu := Nat.mul_le_mul_right L hj
  have hw := (cuenta hc).trans (Nat.mul_le_mul_right L hr)
  rw [add_mul r,one_mul] at h2
  have hf := hK hx hy hb hh hn h1 hj (by rw [hd]; omega) hv
  have := Nat.mul_le_mul_left K (show desacuerdos n x y+1≤r*L+L by omega)
  omega

#print Concentracion
#print axioms cuenta
#print axioms prefijo
end Camaleonas.Intervalos
