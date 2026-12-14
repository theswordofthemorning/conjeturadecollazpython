/- La pregunta del factor 729 tras retirar las clases de descenso certificadas. -/
import PlazoNucleo
import MenoresCimas

namespace PodaM
open Salidas PruebaM Copa NucleoPositivo

def Pendiente (a : Nat) :=
  39≤a ∧ a%2=1 ∧ ¬Cubierto (a+1) ∧ (a-35)/2%2048≠627 ∧ ¬Debuta a

theorem primera_bajada {a : Nat} (ho : a%2=1) (hc : Cubierto (a+1)) :
    ∃ c, 0<c ∧ c<a ∧ Junta (M a) (M c) := by
  obtain ⟨k,d,m,hf,he⟩ := hc
  have cotas : ∀ t ∈ pares, 1<t.2 ∧ t.2<2^(t.1-2) := by decide +kernel
  have hh : 1<d ∧ d<2^(k-2) := cotas _ hf
  have hs : 2^(k-2)≤2^(k-2)*(2*m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hv := impares_solo (a/2)
  rw [show 2*(a/2)+1=a by omega,show 2*(a/2)+2=a+1 by omega] at hv
  have hb : iterar (k+1) (Z (a+1))=iterar (k+1) (Z (a+1-d)) := by
    rw [he]; exact (borde hf m).1
  refine ⟨a+1-d,by omega,by omega,TresUnos.trans hv ⟨a+1+(k+1),a+1-d+(k+1),?_⟩⟩
  rw [sumar (a+1),sumar (a+1-d),cima,cima,hb]

theorem segunda_bajada {a : Nat} (ha : 39≤a) (ho : a%2=1) (hc : (a-35)/2%2048=627) :
    Junta (M a) (M (a-3)) := by
  have ht := (PruebaM.catorce ((a-35)/2)).mpr (Or.inl hc)
  rw [show 32+2*((a-35)/2)=a-3 by omega,show 36+2*((a-35)/2)=a+1 by omega] at ht
  obtain ⟨i,j,_,_,he⟩ := ht
  have hv := impares_solo (a/2)
  rw [show 2*(a/2)+1=a by omega,show 2*(a/2)+2=a+1 by omega] at hv
  refine TresUnos.trans hv ⟨a+1+j,a-3+i,?_⟩
  rw [sumar (a+1),sumar (a-3),cima,cima,he]

theorem resto : Mersenne ↔ ∀ a, Pendiente a → Junta (M a) (729*M a) := by
  constructor
  · exact fun h a ha => mersenne.mp h a (by have := ha.1; omega) ha.2.1
  intro h a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases h0 : a<36
    · exact (salida a).mpr (inicial ha h0)
    by_cases he : a%2=0
    · have hg := impares_solo ((a-2)/2)
      rw [show 2*((a-2)/2)+1=a-1 by omega,show 2*((a-2)/2)+2=a by omega] at hg
      exact (mismo_fin hg).mp (ih _ (by omega) (by omega))
    by_cases h1 : a=37
    · rw [h1]
      exact ⟨340,by decide +kernel⟩
    by_cases hc : Cubierto (a+1)
    · obtain ⟨c,hp,hl,hj⟩ := primera_bajada (by omega) hc
      exact (mismo_fin hj).mpr (ih c hl hp)
    by_cases hu : (a-35)/2%2048=627
    · exact (mismo_fin (segunda_bajada (by omega) (by omega) hu)).mpr
        (ih _ (by omega) (by omega))
    have hv : Junta (M a) (729*M a) := by
      by_cases hd : Debuta a
      · exact ⟨a+33,a+33,(exacto (by omega) (by omega) (by omega) (by omega)).mpr ⟨rfl,rfl,hd⟩⟩
      exact h _ ⟨by omega,by omega,hc,hu,hd⟩
    have hg : Junta (729*M a) (M (a-14)) := ⟨38,24,desplazar (by omega)⟩
    exact (mismo_fin (TresUnos.trans hv hg)).mpr (ih _ (by omega) (by omega))

theorem demora {a i j : Nat} (ha : Pendiente a)
    (he : iterar i (M a)=iterar j (729*M a)) : a+33<max i j := by
  obtain ⟨hl,ho,_,_,hd⟩ := ha
  by_cases h : a+33<max i j
  · exact h
  exact False.elim (hd ((exacto hl ho (by omega) (by omega)).mp he).2.2)

#print axioms resto
#print axioms demora
end PodaM
