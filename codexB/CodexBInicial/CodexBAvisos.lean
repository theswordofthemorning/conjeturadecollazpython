import UnSigno
/- Codex B. Todas las cabeceras con w ≥ 14 y aviso izquierdo activo. -/
namespace CodexBAvisos
open Salidas Reinicios UnSigno

structure Ficha where
  h : Nat
  y : Nat
  d : Nat
  b : Nat

def filas : List Ficha :=
  [⟨6471,4095,9,81⟩, ⟨8359,7935,8,243⟩, ⟨12135,10239,11,27⟩,
   ⟨18203,10239,12,9⟩, ⟨26159,24831,8,243⟩, ⟨32767,16383,15,1⟩,
   ⟨44903,37887,11,27⟩, ⟨45307,28671,9,81⟩, ⟨47195,44799,8,243⟩,
   ⟨50971,28671,12,9⟩, ⟨65535,32767,15,1⟩]

def valida (f : Ficha) : Bool :=
  decide (0<f.y ∧ f.y<f.h ∧ 2^f.d*f.b≤65536 ∧
    iterar 16 f.h%3≠0 ∧ iterar f.d f.y=iterar 16 f.h/3 ∧
    3^peso 16 f.h=3*(3^peso f.d f.y*f.b))

set_option maxHeartbeats 0 in
theorem calculo : filas.all valida=true := by decide +kernel

def origen (f : Ficha) (q : Nat) := f.h+65536*q
def testigo (f : Ficha) (q : Nat) := f.y+2^f.d*f.b*q

theorem extiende {h y j d b : Nat} (p : 0<y) (m : y<h)
    (u : 2^d*b≤2^j) (r : iterar j h%3≠0)
    (e : iterar d y=iterar j h/3)
    (c : 3^peso j h=3*(3^peso d y*b)) (q : Nat) :
    let x:=h+2^j*q
    let z:=y+2^d*b*q
    iterar j x%3≠0 ∧ 0<z ∧ z<x ∧ iterar d z=izquierda (iterar j x) := by
  dsimp only [izquierda]
  have v:=Nat.mul_le_mul_right q u
  rw [Nat.mul_assoc] at v
  rw [(alzar j h q).1,Nat.mul_assoc (2^d),(alzar d y _).1,c,e,
      ←Nat.mul_assoc (3^peso d y),Nat.mul_assoc 3]
  omega

theorem visita_fija {f : Ficha} (mem : f ∈ filas) (q : Nat) :
    let x:=origen f q
    let y:=testigo f q
    iterar 16 x%3≠0 ∧ 0<y ∧ y<x ∧
    iterar f.d y=izquierda (iterar 16 x) := by
  have v := List.all_eq_true.mp calculo f mem
  simp only [valida,decide_eq_true_eq] at v
  obtain ⟨p,m,d,r,e,b⟩:=v
  exact extiende (j:=16) p m d r e b q

theorem basta {f : Ficha} (mem : f ∈ filas) (q : Nat)
    (a : visita (origen f q) (iterar 16 (origen f q)) ∨
        visita (origen f q) (derecha (iterar 16 (origen f q)))) :
    socio (origen f q) := by
  rcases a with g|g
  · obtain ⟨y,h,m,d,e⟩:=g
    exact ⟨y,h,m,16,d,e.symm⟩
  obtain ⟨p,h,m,e⟩:=visita_fija mem q
  exact ambos p ⟨testigo f q,h,m,f.d,e⟩ g

theorem cuatro (t : Nat) :
    (∃ f ∈ filas, origen f (7+9*t)=503655+589824*t) ∧
    (∃ f ∈ filas, origen f (1+9*t)=112731+589824*t) ∧
    (∃ f ∈ filas, origen f (4+9*t)=288303+589824*t) ∧
    (∃ f ∈ filas, origen f (5+9*t)=336039+589824*t) := by
  refine ⟨⟨⟨44903,37887,11,27⟩,?_,?_⟩,
          ⟨⟨47195,44799,8,243⟩,?_,?_⟩,
          ⟨⟨26159,24831,8,243⟩,?_,?_⟩,
          ⟨⟨8359,7935,8,243⟩,?_,?_⟩⟩ <;>
    first | (simp [filas]) | (simp [origen]; omega)

/- La hipótesis de producto se verifica con los dos cálculos externos. -/
def cota (r : Nat) : Nat :=
  match r with
  | 112731 => 3836987 *
      2389006197310528380148091852019694320045696532467043107825790244610703660865763723980190754761178964192634
  | 288303 => 3848661 *
      2389006197310528380148091852019694320045696532467043107825790244610703660865763723980190754761178964192634
  | 336039 => 3850453 *
      2389006197310528380148091852019694320045696532467043107825790244610703660865763723980190754761178964192634
  | 503655 => 3850682 *
      2381383717486223112378440172397138732937094705323750846353971072208535967806089721197550176846290708575662

  | _ => 2^373*3^14

theorem umbral {r pendientes : Nat}
    (h : r ∈ [112731,288303,336039,503655])
    (p : pendientes ≤ cota r) :
    10000000*pendientes < 2^373*3^14 := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10000000 p)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e <;> subst r <;> decide +kernel

#print axioms calculo
#print axioms visita_fija
#print axioms basta
#print axioms cuatro
#print axioms umbral
end CodexBAvisos
