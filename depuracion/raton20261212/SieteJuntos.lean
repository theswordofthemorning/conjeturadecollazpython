/- Los siete candidatos llegan juntos. El primer encuentro se prescribe
   incluso si al buscar atajos se permiten dos relojes sin límite. -/
import TablasOcho
import DemoraOcho

namespace Transporte
open Salidas Copa Demora

def Vertical (k H M : Nat) := ∀ j, 1≤j → j≤7 →
  Primero (fila k) (sitio k j) H H M

def Cruzada (k H M : Nat) := ∀ j, j≤7 →
  Primero (fila k) (sitio (k/2) j) H (H-1) M

theorem salidaA {H M k z : Nat} (hh : 110≤H) (hm : 2<M) (hl : Llega M)
    (hf : Final (H-108) z M) (hp : Perfil k 106 (z+1) (z+1) z) :
    Vertical k H M ∧ Vertical (k/2) (H-1) M := by
  obtain ⟨hx,hy,ht⟩ := hp
  constructor
  · intro j hj hu
    rw [show H=107+(H-108)+1 by omega]
    exact consecutivos hm hl hf (.inr ⟨hx,(ht j hj hu).1⟩)
  · intro j hj hu
    rw [show H-1=106+(H-108)+1 by omega]
    exact consecutivos hm hl hf (.inr ⟨hy,(ht j hj hu).2⟩)

theorem salidaB {H M k z : Nat} (hh : 91≤H) (hm : 2<M) (hl : Llega M)
    (hf : Final (H-89) z M) (hp : Perfil k 87 z (z+1) (z+1)) :
    Vertical k H M ∧ Cruzada k H M := by
  obtain ⟨hx,hy,ht⟩ := hp
  constructor
  · intro j hj hu
    rw [show H=88+(H-89)+1 by omega]
    exact consecutivos hm hl hf (.inl ⟨hx,(ht j hj hu).1⟩)
  · intro j hj
    have he : iterar 87 (sitio (k/2) j)=z+1 := by
      by_cases h0 : j=0
      · rw [h0,cero]; exact hy
      exact (ht j (by omega) hj).2
    have hg := consecutivos (a:=88) (b:=87) (x:=fila k) (y:=sitio (k/2) j) hm hl hf
      (.inl ⟨hx,he⟩)
    rwa [show 88+(H-89)+1=H by omega,show 87+(H-89)+1=H-1 by omega] at hg

theorem ambas (H A : Nat) (hh : 110≤H) :
    ∃ k M, A<k ∧ 2<M ∧ Llega M ∧ Pasa k 106 ∧
      Vertical k H M ∧ Vertical (k/2) (H-1) M := by
  obtain ⟨v,M,hv,hm,hl,hf⟩ := construir (H-108) zA 54 A (by omega) (by decide)
  have h0 : A<baseA+2^107*v := by unfold baseA; omega
  exact ⟨_,_,h0,hm,hl,pasaA v,salidaA hh hm hl hf (casoA v)⟩

theorem aislada (H A : Nat) (hh : 91≤H) :
    ∃ k M, A<k ∧ 2<M ∧ Llega M ∧ Vertical k H M ∧ Cruzada k H M := by
  obtain ⟨v,M,hv,hm,hl,hf⟩ := construir (H-89) zB 46 A (by omega) (by decide)
  have h0 : A<baseB+2^88*v := by unfold baseB; omega
  exact ⟨_,_,h0,hm,hl,salidaB hh hm hl hf (casoB v)⟩

#print axioms ambas
#print axioms aislada
end Transporte
