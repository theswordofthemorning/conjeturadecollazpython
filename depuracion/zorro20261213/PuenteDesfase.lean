/- Desfase de una cadena de encuentros en el mapa atajado.
   Los plazos de los dos extremos pueden ser distintos. -/
import PlazoSesgado
namespace PuenteDesfase
open Salidas

-- Estimaciones universales para bajar y volver a subir.
theorem bajar (n x : Nat) : x ≤ 2^n * iterar n x := by
  induction n generalizing x with
  | zero => simp [iterar]
  | succ n ih =>
    have h : x ≤ 2*T x := by unfold T; split <;> omega
    rw [abrir,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left 2 (ih (T x)))

theorem volver (n x : Nat) : 2^n * (iterar n x + 1) ≤ 3^n * (x+1) := by
  induction n generalizing x with
  | zero => simp [iterar]
  | succ n ih =>
    have h : 2*(T x+1) ≤ 3*(x+1) := by unfold T; split <;> omega
    rw [abrir,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc,
        Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T x)))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h

-- Entre dos incidencias del mismo intermediario hay un desplazamiento
-- firmado. f y b suman las partes positivas y negativas. u y v llevan
-- desde el primer y el último enlace hasta la fecha máxima de enlace.
inductive Camino : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | enlace {x i y j} (e : iterar i x = iterar j y) :
      Camino x i y j 0 0 0 0
  | agregar {x i z l r y j f b u v} (e : iterar i x = iterar l z)
      (c : Camino z r y j f b u v) :
      Camino x i y j (f+(r-l)) (b+(l-r)) (r+u-l) (v+(l-(r+u)))

theorem unir {x i z l r y j u v : Nat}
    (a : iterar i x = iterar l z) (b : iterar (r+u) z = iterar (j+v) y) :
    iterar (i+(r+u-l)) x = iterar (j+(v+(l-(r+u)))) y := by
  have p := RelevoSiete.extender a (r+u-l)
  have q := RelevoSiete.extender b (l-(r+u))
  rw [show l+(r+u-l)=r+u+(l-(r+u)) by omega] at p
  rw [← Nat.add_assoc j]
  exact p.trans q

theorem pico {x i y j f b u v : Nat} (c : Camino x i y j f b u v) :
    iterar (i+u) x = iterar (j+v) y ∧ u≤f ∧ v≤b ∧ u+b=v+f := by
  induction c with
  | enlace e => exact ⟨e,by omega⟩
  | agregar e _ ih => exact ⟨unir e ih.1,by omega⟩

-- Rectángulos de exclusión. El reloj más corto dispone del extra d.
def Corte (x y P Q d U : Nat) : Prop :=
  ∀ i j, i≤P+U → j≤Q+U → (i≤P+d ∨ j≤Q+d) → iterar i x ≠ iterar j y

-- Desde el último bit fijado el peso puede aumentar a lo sumo una
-- unidad por paso, independientemente de la paridad de los representantes.
open TresUnos
theorem tramo (p k x : Nat) :
    peso p x ≤ peso (p+k) x ∧ peso (p+k) x ≤ peso p x+k := by
  induction p generalizing x with
  | zero =>
    simp only [Nat.zero_add,peso]
    constructor
    · omega
    · induction k generalizing x with
      | zero => simp [peso]
      | succ k ih => rw [peso]; have := ih (T x); omega
  | succ p ih =>
    rw [Nat.succ_add,peso,peso]
    have := ih (T x)
    omega

theorem desdeRigidez {x y P Q d U a b : Nat}
    (antes : ∀ i j, i≤P → j≤Q → i+Q=j+P → iterar i x ≠ iterar j y)
    (margen : b+peso Q y+d < a+peso P x)
    (ley : ∀ i j, i≤P+U → j≤Q+U → (i≤P+d ∨ j≤Q+d) →
       iterar i x=iterar j y → i+Q=j+P ∧ a+peso i x=b+peso j y) :
    Corte x y P Q d U := by
  intro i j hi hj corto eq
  obtain ⟨e,w⟩ := ley i j hi hj corto eq
  by_cases h : i ≤ P
  · exact antes i j h (by omega) e eq
  have r := tramo P (i-P) x
  have s := tramo Q (j-Q) y
  rw [show P+(i-P)=i by omega] at r
  rw [show Q+(j-Q)=j by omega] at s
  omega

-- Sólo los redondeos de las fórmulas. No es un umbral para la ley asintótica.
theorem plazosComunes {h d : Nat} (grande : 2000000 ≤ h)
    (ruta : d ≤ 9*h/20000) :
    let D := h/10000 + 4*(h/1250-d)/11
    d ≤ 9*h/40000+D ∧ (d ≤ h/5000 → d+h/3000 ≤ 9*h/40000+D) := by
  dsimp
  omega

theorem dosLados {x i y j f b u v P Q d U : Nat}
    (c : Camino x i y j f b u v) (h : Corte x y P Q d U)
    (a : i≤P) (e : j≤Q) (m : u≤U) (n : v≤U) :
    P+d<i+u ∧ Q+d<j+v ∧ d<f ∧ d<b := by
  obtain ⟨eq,s,t,_⟩ := pico c
  have r : ¬(i+u≤P+d ∨ j+v≤Q+d) :=
    fun w => h _ _ (by omega) (by omega) w eq
  omega

theorem uno {x i y j z l r P Q d U : Nat}
    (h : Corte x y P Q d U) (a : i≤P) (e : j≤Q)
    (m : r≤l+U) (n : l≤r+U) (p : iterar i x=iterar l z)
    (q : iterar r z=iterar j y) : False := by
  have c := Camino.agregar p (Camino.enlace q)
  have w := dosLados c h a e (by omega) (by omega)
  omega

-- Con dos intermediarios, el máximo tiene que estar en el enlace interior.
theorem dos {x i y j z l r t s k P Q d U : Nat}
    (h : Corte x y P Q d U) (a : i≤P) (e : j≤Q)
    (m : (r-l)+(k-s)≤U) (n : (l-r)+(s-k)≤U)
    (p : iterar i x=iterar l z) (q : iterar r z=iterar s t)
    (w : iterar k t=iterar j y) :
    P+d+l < i+r ∧ Q+d+k < j+s := by
  have c := Camino.agregar p (Camino.agregar q (Camino.enlace w))
  have z' := dosLados c h a e (by omega) (by omega)
  omega

-- Fracciones comprobadas tras quitar denominadores. El primer par de cotas
-- es para el incremento de niveles, el tercero para la pérdida Y frente a Z.
theorem ritmos :
    24954*48723*960 > 117*100000*99700 ∧
    50977*960225*1000 < 123*4*99700*1000000 ∧
    4*152*4*49850*1000000 > 11*1127*960225*10000 + 11*4*49850*1000000 := by
  decide +kernel

theorem alturas :
    4*16 < 6*11 ∧
    1000000 - 225 - 1585*(123+6) > 795000 ∧
    1000000 - 225 > 999000 ∧
    585*(2150-795) < 1000*(795-1) ∧
    585*(2150-795) < 1000*(999-117) ∧
    585*(2150-999) < 1000*(795-117) := by
  decide +kernel

-- Se deja que i o j supere su plazo de base mientras no lo supere
-- la fecha prolongada más allá del límite largo.
theorem flexible {x i y j f b u v P Q d U : Nat}
    (c : Camino x i y j f b u v) (h : Corte x y P Q d U)
    (m : i+u≤P+U) (n : j+v≤Q+U) :
    P+d<i+u ∧ Q+d<j+v := by
  have eq := (pico c).1
  have r : ¬(i+u≤P+d ∨ j+v≤Q+d) := fun w => h _ _ m n w eq
  omega

-- Un ejemplo de control, sin ninguna hipótesis asintótica. Los primeros
-- contactos exteriores son a fecha uno y la fecha máxima cae en el centro.
theorem ejemploCorte : Corte 14 29 1 1 0 8 := by
  have a : ∀ i : Fin 10, ∀ j : Fin 10,
      (i.val≤1 ∨ j.val≤1) → iterar i.val 14 ≠ iterar j.val 29 := by
    decide +kernel
  intro i j u v m
  exact a ⟨i,by omega⟩ ⟨j,by omega⟩ m

theorem ejemploCamino : Camino 14 1 29 1 1 2 1 2 := by
  have e : iterar 1 14 = iterar 2 9 := by decide +kernel
  have f : iterar 3 9 = iterar 4 19 := by decide +kernel
  have g : iterar 2 19 = iterar 1 29 := by decide +kernel
  exact Camino.agregar e (Camino.agregar f (Camino.enlace g))

#print axioms ejemploCorte
#print axioms ejemploCamino
#print axioms tramo
#print axioms desdeRigidez
#print axioms plazosComunes
#print axioms flexible
#print axioms bajar
#print axioms volver
#print axioms unir
#print axioms pico
#print axioms dosLados
#print axioms uno
#print axioms dos
#print axioms ritmos
#print axioms alturas
end PuenteDesfase
