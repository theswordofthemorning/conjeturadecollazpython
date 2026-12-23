import CodexBListaProtegida

/- Codex B · Diámetro mínimo dos para los cruces entre viajeros
   protegidos. Toda lista se recorre intercalando un mismo padre. -/
namespace CodexBDiametroProtegido
open Salidas (T iterar)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro)
open CodexBTresTritosDeReserva (guarda)
open CodexBPorSeiscientosTreintaYNueve (entra sale centro)
open CodexBListaProtegida (protegida sirve todas completa lee)
open CodexBCadenasDeVeintisiete (PadreW ultimo exacta fin pasa llega)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBUnaFlechaImposible (datos imposible)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {r s : PadreW} {x y k : ℕ} {L : List PadreW}

def H : PadreW := ⟨639,centro⟩
def intercala : List PadreW → List PadreW
  | [] => []
  | s::L => H::s::intercala L

theorem longitud (L : List PadreW) : (intercala L).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [intercala,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem llega_al_mismo (r : PadreW) (L : List PadreW) :
    ultimo r (intercala L)=ultimo r L := by
  induction L generalizing r with
  | nil => rfl
  | cons s L ih => exact ih s

theorem siempre (r : PadreW) (L : List PadreW) : sirve r (intercala L) := by
  induction L generalizing r with
  | nil => exact True.intro
  | cons s L ih => exact ⟨entra r.property centro (by decide),sale s.property,ih s⟩

theorem lista (r : PadreW) (L : List PadreW) :
    ∃ i<2^(54*L.length+12)*27, ∃ j<3^(34*L.length+3)*2^12, ∀ n,
      protegida (intercala L) (P r.val (i+2^(54*L.length+12)*27*n))
        (P (ultimo r L).val (j+3^(34*L.length+3)*2^12*n)) := by
  have f := todas (siempre r L)
  rw [completa,longitud,llega_al_mismo,←mul_assoc 27 2,←mul_assoc 17 2] at f
  exact f

theorem cita (h : protegida (intercala L) y x) :
    guarda y ∧ guarda x ∧ fin x ∧ iterar (54*L.length+1) y=T x := by
  obtain ⟨⟨a,b⟩,e,u⟩ := lee h
  have v := llega a
  rw [longitud,←mul_assoc] at v
  exact ⟨e,u,b,v⟩

def alcanza (k : ℕ) := ∀ r s : PadreW, ∃ L : List PadreW, L.length≤k ∧ ultimo r L=s ∧
    ∃ y x, En r.val y ∧ protegida L y x

theorem dos : alcanza 2 := by
  intro r s
  obtain ⟨i,_,j,_,f⟩ := lista r [s]
  exact ⟨intercala [s],le_rfl,rfl,_,_,dentro r.property _,f 0⟩

theorem necesaria (h : alcanza k) : 2≤k := by
  let a : PadreW := ⟨91,datos.1⟩
  let b : PadreW := ⟨2715,datos.2.1⟩
  obtain ⟨L,l,t,y,x,e,u⟩ := h a b
  rcases L with _|⟨s,_|⟨d,L⟩⟩
  · have m : a=b := t
    exact absurd (congrArg Subtype.val m : (91:ℕ)=2715) (by decide)
  · have m : s=b := t
    subst s
    obtain ⟨_,z,f,g,j⟩ := u
    exact (imposible e f g (lee j).2.1.2).elim
  simp only [List.length_cons] at l;omega

theorem minimo : IsLeast {k : ℕ | alcanza k} 2 := ⟨dos,fun _ h=>necesaria h⟩

end CodexBDiametroProtegido
#print axioms CodexBDiametroProtegido.lista
#print axioms CodexBDiametroProtegido.cita
#print axioms CodexBDiametroProtegido.minimo
