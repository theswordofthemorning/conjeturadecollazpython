import CodexBDistanciaElegida
import CodexBFilasDescenso

/- Codex B · Cualquier clase contiene bloques tan largos como se pida
   de parejas separadas a escala R. Las V son distintas, pero todas
   pasan juntas por el mismo punto con los mismos dos relojes. -/
namespace CodexBUvesJuntas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBDistanciaElegida
open CodexBCadenaDeRelevos (cadena invierte)
open CodexBTrazo (Trazo)
open CodexBVisita (paso)
open CodexBVertice (EsV)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y a u z h w R D s t i j k : ℕ}
set_option maxHeartbeats 2600000

def V (D x : ℕ) := 2*iterar (largo D+2) x

theorem creciente (r : s<t) (R a : ℕ) : P R a s<P R a t := by
  have := Nat.mul_lt_mul_of_pos_left r (by unfold periodo;positivity : 0<periodo R)
  unfold P;omega

theorem distintas (p : Pareja D R x) (q : Pareja D R y) (r : x<y) :
    V D x<V D y := by
  obtain ⟨m,f⟩ := p.2.2.lista.impares
  obtain ⟨n,g⟩ := q.2.2.lista.impares
  have u := ImparesSocio.racha f
  have v := ImparesSocio.racha g
  have l := Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_mul_lt_mul_left (by omega : 2^largo D*m<2^largo D*n))
    (by positivity : 0<3^largo D)
  have e := (CodexBDespuesDeLaV.cuatro p.2.2.lista.impares p.2.2.lista.pares).1
  have b := (CodexBDespuesDeLaV.cuatro q.2.2.lista.impares q.2.2.lista.pares).1
  unfold V;omega

theorem separadas (p : Pareja D R x) (q : Pareja D R y)
    (r : x<y) (l : k≤R) : ¬cadena 45 k x y ∧ ¬cadena 45 k (x/2) (y/2) := by
  obtain ⟨A,_,_,_,_⟩ := par p
  obtain ⟨B,C,_,_,_⟩ := par q
  constructor
  · intro e
    have := (todo_menor q r (invierte e)).2 l
    omega
  intro e
  exact l.not_gt (heredada q (by omega) (invierte e))

theorem misma (p : Pareja D R x) (f : Trazo (largo D+2+h) (largo D+w) x z) :
    EsV (V D x) ∧ Trazo (1+h) w (V D x) z ∧
    Trazo (largo D+1+h) (largo D+w) (x/2) z := by
  have A := p.2.2.lista
  have l := A.largo
  have u := CodexBCapaClasica.mitad (by omega) A.impares A.pares
  have E := CodexBLongitudDelVector.punto A.impares A.pares (by omega)
  have F := congrArg Prod.snd E.2
  simp only [Prod.snd_sub,CodexBCartografia.marca] at F
  have G := (CodexBDespuesDeLaV.cuatro A.impares A.pares).2
  obtain ⟨⟨g,_⟩,s⟩ := CodexBTrazo.corta f
  have H : Trazo h w (iterar (largo D+2) x) z := ⟨g,by omega⟩
  refine ⟨u.1,?_,?_⟩
  · have f₁ : Trazo 1 0 (V D x) (iterar (largo D+2) x) :=
      (CodexBTrazo.nulo _).mpr (by unfold V;rw [pow_one])
    simpa only [zero_add] using CodexBTrazo.junta f₁ H
  exact CodexBTrazo.junta ⟨E.1.symm,by omega⟩ H

def base (_R a : ℕ) := 65535+589824*a
def modulo (R : ℕ) := 589824*periodo R

theorem forma (R a t : ℕ) : P R a t=base R a+modulo R*t := by
  unfold P base modulo
  ring

theorem bloques (g : 2≤D) (l : D≤R) (e : 0<u) (L B : ℕ) :
    ∃ a<periodo R, (∀ i, Pareja D R (P R a i)) ∧
    ∃ W, ∀ w≥W, ∃ H, ∀ h≥H, ∃ t>B,
    ∀ i≤L, let x := P R a (t+i)
           let z := iterar (largo D+2+h) u
           Trazo (largo D+2+h) (largo D+w) x z ∧ EsV (V D x) ∧
           Trazo (1+h) w (V D x) z ∧
           Trazo (largo D+1+h) (largo D+w) (x/2) z := by
  obtain ⟨a,r,F⟩ := fabrica g l
  have q : 0<modulo R := by unfold modulo periodo;positivity
  have v : base R a<modulo R := by unfold base modulo;omega
  obtain ⟨W,J⟩ := CodexBFilasDescenso.fase e q L B 0
  refine ⟨a,r,F,W,fun w y=>?_⟩
  obtain ⟨H,U⟩ := J (largo D+w) (by omega)
  refine ⟨H,fun h k=>?_⟩
  obtain ⟨t,s,_,f⟩ := U (largo D+2+h) (by omega)
  refine ⟨t,s,fun i hi=>?_⟩
  have z := f i hi (base R a) v
  rw [←forma] at z
  exact ⟨z,misma (F _) z⟩

end CodexBUvesJuntas
#print axioms CodexBUvesJuntas.distintas
#print axioms CodexBUvesJuntas.separadas
#print axioms CodexBUvesJuntas.misma
#print axioms CodexBUvesJuntas.bloques
