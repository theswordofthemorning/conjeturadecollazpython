import CodexBRedReducida45

/- Codex B · Una tarjeta fija d bits adicionales del índice en el
   padre r. Habilita las fechas 16+d y 17+d. Sólo el primer bloque
   usa la fecha 45. Los datos propuestos se comprueban más abajo. -/
namespace CodexBTarjetas45
open Salidas (iterar)
open Reinicios (peso)
open CodexBArranque (P)
open CodexBSemillaLigera (tabla tabla_ok)
open CodexBEncuentroDieciseis (viajero)
open CodexBMapaDeBits (lee_lista)
open CodexBResiduoTrazo (avanza modulo)

structure Ficha where
  r : ℕ
  t : ℕ
  d : ℕ
  g : ℕ
  h : ℕ
deriving DecidableEq

def finales : List Ficha :=
  [
    ⟨370927,3479905,28,558043,16⟩,
    ⟨369279,28208510,28,4523560,16⟩,
    ⟨247527,31855170,28,5108344,16⟩,
    ⟨347167,91544535,28,14680222,16⟩,
    ⟨157863,170979496,28,27418534,16⟩,
    ⟨156507,251227794,28,40287274,16⟩,
    ⟨110127,42479167,28,20436073,17⟩,
    ⟨263527,100291342,28,48248620,17⟩,
    ⟨32103,105866788,28,50930881,17⟩,
    ⟨448959,112614141,28,54176929,17⟩,
    ⟨133723,26416633,28,38125906,18⟩,
    ⟨46107,122857474,28,177314515,18⟩,
    ⟨352671,132553870,28,191308876,18⟩,
    ⟨17535,9114542,28,39463792,19⟩,
    ⟨12591,45656136,28,197680174,19⟩,
    ⟨466023,46517456,28,604228462,20⟩,
    ⟨228591,171813327,28,2231732122,20⟩,
    ⟨585799,209715935,28,8172179620,21⟩]

def auxiliares : List Ficha :=
  [
    ⟨515431,342,11,2402278,15⟩,
    ⟨143611,8418500,25,97200259,18⟩,
    ⟨134127,31445167,26,181533427,18⟩,
    ⟨258751,4279879,23,197662471,18⟩,
    ⟨60135,6505299,26,112665571,19⟩,
    ⟨92923,11744,16,208279141,19⟩,
    ⟨92923,11744,15,416558282,19⟩,
    ⟨256743,28874920,26,500086060,19⟩,
    ⟨75547,36697756,26,635570107,19⟩,
    ⟨60447,4145490,24,861551179,20⟩,
    ⟨358491,164435,19,1093581223,20⟩,
    ⟨303975,48624037,27,1263182875,20⟩,
    ⟨227071,46930250,26,2438361421,20⟩,
    ⟨374875,7381953,23,3068361376,20⟩,
    ⟨555099,513960,19,3418104157,20⟩,
    ⟨151167,37282,19,743838442,21⟩,
    ⟨544383,212044,19,4230622843,21⟩,
    ⟨373375,2584673,22,6446027545,21⟩,
    ⟨14427,22067364,26,10319013385,22⟩]

def fichas := finales ++ auxiliares
def padres := finales.map Ficha.r
def Ficha.w (a : Ficha) (n : ℕ) := P a.r (a.t+2^a.d*n)
def Ficha.bien (a : Ficha) : Bool :=
  tabla.testBit a.r && decide (a.r<589824) && decide (a.t<2^a.d) &&
    a.g==iterar (16+a.d) (a.w 0) && a.h==2+peso (16+a.d) (a.w 0) &&
    decide (a.g<3^a.h)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem todas : fichas.all Ficha.bien=true := by decide +kernel
theorem ultima : finales.all (fun a=>a.d==28)=true := by decide +kernel
theorem previas : auxiliares.all (fun a=>decide (a.d<28))=true := by decide +kernel
theorem cantidad : padres.length=18 ∧ padres.Nodup := by decide +kernel

attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes tabla fichas
variable {a : Ficha} {n z : ℕ}

theorem datos (p : a∈fichas) : a.r∈QuinceMenos.pendientes ∧ a.r<589824 ∧ a.t<2^a.d ∧
    a.g=iterar (16+a.d) (a.w 0) ∧ a.h=2+peso (16+a.d) (a.w 0) ∧ a.g<3^a.h := by
  have f := List.all_eq_true.mp todas _ p
  simp only [Ficha.bien,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,tabla_ok] at f
  obtain ⟨⟨⟨⟨⟨u,r⟩,t⟩,g⟩,h⟩,l⟩ := f
  exact ⟨lee_lista u,r,t,g,h,l⟩

theorem residuo (p : a∈fichas) (n : ℕ) : a.w n%589824=a.r := by
  rw [Ficha.w,P,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (datos p).2.1]

theorem viaja (p : a∈fichas) (n : ℕ) : viajero (a.w n) := by
  rw [viajero,residuo p];exact (datos p).1

theorem afin (p : a∈fichas) (n : ℕ) : iterar (16+a.d) (a.w n)=a.g+3^a.h*n := by
  obtain ⟨_,_,_,g,h,_⟩ := datos p
  have e : a.w n=a.w 0+modulo (16+a.d) 2*n := by
    unfold Ficha.w P modulo
    rw [pow_add]
    ring
  rw [e,(avanza _ _ _ _).1,←g,←h]

theorem cubre (p : a∈fichas) (g : z%3^a.h=a.g) :
    iterar (16+a.d) (a.w (z/3^a.h))=z := by
  rw [afin p,←g,Nat.mod_add_div]

theorem fin (p : a∈finales) : a.d=28 := beq_iff_eq.mp (List.all_eq_true.mp ultima _ p)
theorem antes (p : a∈auxiliares) : a.d<28 :=
  of_decide_eq_true (List.all_eq_true.mp previas _ p)

end CodexBTarjetas45
#print axioms CodexBTarjetas45.cantidad
#print axioms CodexBTarjetas45.afin
#print axioms CodexBTarjetas45.cubre
#print axioms CodexBTarjetas45.fin
#print axioms CodexBTarjetas45.antes
