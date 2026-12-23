import CodexBObstaculoDeLosNiveles

/- Codex B · El criterio local de dos niveles se compone sin
   perder nada. Cualquier lista que lo cumpla se realiza sobre
   una subfamilia entera, con final exacto. -/
namespace CodexBListasDeCincoNiveles
open Salidas (iterar T)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En dentro)
open CodexBTresTritosDeReserva (guarda)
open CodexBCadenasDeVeintisiete (PadreW ultimo)
open CodexBListaProtegida (protegida sirve todas completa lee)
open CodexBCincoNiveles (admite entrada bloqueo)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBEnlaceDeLosNiveles (suficiente)
open CodexBObstaculoDeLosNiveles (necesario)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {r s : PadreW} {x y i j : ℕ} {L : List PadreW}

def posible : PadreW → List PadreW → Prop
  | _,[] => True
  | r,s::L => admite r.val s.val ∧ posible s L

def ocurre (r : PadreW) (L : List PadreW) := ∃ y x, En r.val y ∧ protegida L y x
def directa (i j : ℕ) := ∃ y x, En i y ∧ En j x ∧ guarda y ∧ guarda x ∧ Cruce y x

theorem necesaria (e : En r.val y) (a : protegida L y x) : posible r L := by
  induction L generalizing r y with
  | nil => exact True.intro
  | cons s L ih =>
    obtain ⟨_,z,h,p,c⟩ := a
    exact ⟨necesario e h p (lee c).2.1.2,ih (r:=s) h c⟩

theorem realiza (a : posible r L) : sirve r L := by
  induction L generalizing r with
  | nil => exact True.intro
  | cons s L ih =>
    exact ⟨suficiente r.property s.property a.1,ih a.2⟩

theorem alguna (p : completa r L) : ocurre r L := by
  obtain ⟨_,_,_,_,t⟩ := p
  exact ⟨_,_,dentro r.property _,t 0⟩

theorem criterio (r : PadreW) (L : List PadreW) : ocurre r L ↔ posible r L :=
  ⟨fun ⟨_,_,h,a⟩=>necesaria h a,fun p=>alguna (todas (realiza p))⟩

theorem subfamilia (r : PadreW) (L : List PadreW) : completa r L ↔ posible r L :=
  ⟨fun e=>(criterio r L).mp (alguna e),fun p=>todas (realiza p)⟩

theorem enlace (a : Padre i) (b : Padre j) : directa i j ↔ admite i j := by
  constructor
  · rintro ⟨y,x,c,d,_,e,f⟩
    exact necesario c d f e.2
  intro p
  let r : PadreW := ⟨i,a⟩
  let s : PadreW := ⟨j,b⟩
  obtain ⟨y,x,c,e,d,h,f,k⟩ := (criterio r [s]).mpr ⟨p,True.intro⟩
  exact ⟨y,d,c,h,e,(lee k).2.1,f⟩

theorem generico : directa i j ↔ Padre i ∧ Padre j ∧ admite i j := by
  refine ⟨fun t=>?_,fun ⟨a,b,p⟩=>(enlace a b).mpr p⟩
  obtain ⟨_,_,a,b,_,c,d⟩ := t
  exact ⟨a.1,b.1,necesario a b d c.2⟩

end CodexBListasDeCincoNiveles
#print axioms CodexBListasDeCincoNiveles.criterio
#print axioms CodexBListasDeCincoNiveles.subfamilia
#print axioms CodexBListasDeCincoNiveles.generico
