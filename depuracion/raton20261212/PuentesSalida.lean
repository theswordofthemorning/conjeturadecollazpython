/- De la pareja que queda tras la imitación a una pregunta universal equivalente. -/
import CotaRama
import SalidaVentaja
namespace CotaRama
open Salidas Copa TresUnos SieteRelojes SaltoTrece

def Une (g v : Nat) := Junta (v-1) (3^g*v-1)
def V (k : Nat) := 108*k+81

theorem forma (k : Nat) : V k=4*P k+1 := by unfold V P; omega

theorem par (x d : Nat) :
    Une (2*d) (4*x+1) ↔ Junta x (destino x d) := by
  unfold Une
  rw [Nat.pow_mul,show 3^2=9 by decide,←escala,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact ⟨fun h => trans (vuelta (cuatro x)) (trans h (cuatro _)),
    fun h => trans (cuatro x) (trans h (vuelta (cuatro _)))⟩

theorem impar (x d : Nat) :
    Une (2*d+1) (4*x+1) ↔ Junta x (destino x (d+1)) := by
  have hm : 3^(2*d+1)*(4*x+1)%4=3 := by
    rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod (9^d),Nat.pow_mod]
    simp
  have hp := pareja _ hm
  rw [←par x (d+1)]
  unfold Une
  rw [show 2*(d+1)=2*d+1+1 by omega,Nat.pow_succ' (n:=2*d+1),Nat.mul_assoc 3]
  exact ⟨fun h => trans h hp,fun h => trans h (vuelta hp)⟩

theorem reducir (g x : Nat) :
    Une g (4*x+1) ↔ Junta x (destino x ((g+1)/2)) := by
  rcases (show g=2*(g/2) ∨ g=2*(g/2)+1 by omega) with h|h
  · rw [show (g+1)/2=g/2 by omega]
    exact (show Une g (4*x+1) ↔ Junta x (destino x (g/2)) from
      (by conv => lhs; rw [h]
          exact par x (g/2)))
  rw [show (g+1)/2=g/2+1 by omega]
  conv => lhs; rw [h]
  exact impar x (g/2)

#print axioms impar
#print axioms reducir


def Ley := ∀ x, 0<x → Llega x

theorem directo (h : Ley) (k g : Nat) : Une g (V k) := by
  have hv : 1<V k := by unfold V; omega
  have hw := Nat.le_mul_of_pos_left (V k) (Nat.pow_pos (n:=g) (by decide : 0<3))
  exact comun (h _ (by omega)) (h _ (by omega))

theorem eleccion {G : Nat}
    (h : ∀ k, ∃ g, 1≤g ∧ g≤G ∧ Une g (V k)) : Ley := by
  apply equivalencia.mpr
  intro k
  refine ⟨G+1,by omega,?_⟩
  intro i _
  obtain ⟨l,hl⟩ := familia k i
  obtain ⟨g,hg,hu,he⟩ := h l
  rw [forma,reducir] at he
  refine ⟨(g+1)/2,by omega,by omega,?_⟩
  rw [←concatenar,hl]
  exact he

theorem cotas_por_rama : Ley ↔ ∀ k, ∃ D, 1≤D ∧
    ∀ i, i<2^(Dirigir.cota D 1) →
      ∃ g, 1≤g ∧ g≤2*D ∧ Une g (9^i*V k) := by
  constructor
  · intro h k
    refine ⟨1,by decide,?_⟩
    intro i _
    obtain ⟨l,hl⟩ := familia k i
    rw [forma,←escala,hl,←forma]
    exact ⟨1,by decide,by decide,directo h l 1⟩
  intro h
  apply equivalencia.mpr
  intro k
  obtain ⟨D,hD,ha⟩ := h k
  refine ⟨D,hD,?_⟩
  intro i hi
  obtain ⟨g,hg,hu,he⟩ := ha i hi
  rw [forma,←escala,reducir] at he
  exact ⟨(g+1)/2,by omega,by omega,by rw [←concatenar]; exact he⟩

theorem fijo {g : Nat} (hg : 1≤g) : Ley ↔ ∀ k, Une g (V k) :=
  ⟨fun h k => directo h k g,fun h => eleccion (G:=g) fun k => ⟨g,hg,Nat.le_refl _,h k⟩⟩

theorem dos_salidas : Ley ↔ ∀ k, Une 33 (V k) ∨ Une 153 (V k) := by
  refine ⟨fun h k => Or.inl (directo h k _),?_⟩
  intro h
  apply eleccion (G:=153)
  intro k
  rcases h k with he|he
  · exact ⟨33,by decide,by decide,he⟩
  exact ⟨153,by decide,by decide,he⟩

theorem una_de_dos : Ley ↔ ∀ k,
    Junta (P k) (destino (P k) 17) ∨ Junta (P k) (destino (P k) 77) := by
  rw [dos_salidas]
  apply forall_congr'
  intro k
  rw [forma,reducir,reducir]

#print axioms cotas_por_rama
#print axioms fijo
#print axioms dos_salidas
#print axioms una_de_dos


def U (k : Nat) := 36*k+27

theorem auxiliar (k g : Nat) : Une (g+1) (U k) ↔ Une g (V k) := by
  have h := pareja (U k) (by unfold U; omega)
  have he : 3*U k=V k := by unfold V U; omega
  rw [he] at h
  unfold Une
  rw [Nat.pow_succ,Nat.mul_assoc,he]
  exact ⟨fun hh => trans (vuelta h) hh,fun hh => trans h hh⟩

theorem uno_facil (k : Nat) : Une 1 (U k) := by
  rw [auxiliar k 0]
  exact ⟨0,0,by simp [iterar]⟩

theorem cualquier_salida {g : Nat} (hg : 2≤g) : Ley ↔ ∀ k, Une g (U k) := by
  rw [fijo (by omega : 1≤g-1)]
  apply forall_congr'
  intro k
  rw [←auxiliar,Nat.sub_add_cancel (by omega : 1≤g)]

theorem salidas_reales : Ley ↔ ∀ k, Une 33 (U k) ∨ Une 153 (U k) := by
  constructor
  · exact fun h k => Or.inl ((cualquier_salida (by decide : 2≤33)).mp h k)
  intro h
  apply eleccion (G:=152)
  intro k
  rcases h k with he|he
  · exact ⟨32,by decide,by decide,(auxiliar k 32).mp he⟩
  exact ⟨152,by decide,by decide,(auxiliar k 152).mp he⟩

theorem traduccion (k g : Nat) :
    Une (g+1) (U k) ↔ Junta (P k) (destino (P k) ((g+1)/2)) := by
  rw [auxiliar,forma,reducir]

theorem dieciseis_o_setenta_y_seis : Ley ↔ ∀ k,
    Junta (P k) (destino (P k) 16) ∨ Junta (P k) (destino (P k) 76) := by
  rw [salidas_reales]
  apply forall_congr'
  intro k
  rw [traduccion k 32,traduccion k 152]

#print axioms uno_facil
#print axioms cualquier_salida
#print axioms salidas_reales
#print axioms dieciseis_o_setenta_y_seis
end CotaRama
