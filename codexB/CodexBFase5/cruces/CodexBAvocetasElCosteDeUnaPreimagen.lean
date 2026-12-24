import CodexBAvocetasDeUnaColumnaBinariaATres

/- Codex B · R1160 · Avocetas. Un cálculo con el resto módulo tres elevado a a certifica que una columna se obtiene a partir de una altura permitida. -/
namespace CodexBAvocetasElCosteDeUnaPreimagen
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasDeUnaColumnaBinariaATres (transforma preimagen digito)

def posible : ℕ → ℕ → ℕ → Bool
  | 0,t,_ => decide (t≤7)
  | a+1,t,r => (List.range 4).any fun k =>
      decide (2^(k+1)*r%3=1) && posible a (t+(k+1)) (2^(k+1)*r/3%3^a)

def paso (a t : ℕ) := 2^t*3^a

theorem menor (g : Estable R) (f : Nivel R (128*2^d)) (h : t≤7) :
    Nivel R (paso 0 t*2^d) := by
  rw [paso,pow_zero,mul_one,←pow_add]
  rw [show 128=2^7 by decide,←pow_add] at f
  exact pisos g f (by omega)

theorem aplica (g : Estable R) (f : Nivel R (128*2^d))
    (p : 0<x) (v : x<paso a t*2^d) (l : posible a t (x%3^a)=true) :
    Columna R (paso a t*2^d) x := by
  induction a generalizing t x with
  | zero =>
    rw [posible,decide_eq_true_eq] at l
    exact menor g f l _ p v
  | succ a ih =>
    rw [posible,List.any_eq_true] at l
    obtain ⟨k,_,u⟩ := l
    simp only [Bool.and_eq_true,decide_eq_true_eq] at u
    obtain ⟨w,b⟩ := digito (x:=x) (a:=a) rfl k
    rw [←w,←b] at u
    have r : paso (a+1) t*2^d=3*(paso a t*2^d) := by
      unfold paso
      rw [pow_succ];ring
    rw [r] at v ⊢
    obtain ⟨j,h,z⟩ := preimagen p v u.1
    apply transforma g z
    rw [show 2^(k+1)*(paso a t*2^d)=paso a (t+(k+1))*2^d by
      unfold paso;rw [pow_add];ring] at h ⊢
    exact ih j h u.2

end CodexBAvocetasElCosteDeUnaPreimagen
#print axioms CodexBAvocetasElCosteDeUnaPreimagen.menor
#print axioms CodexBAvocetasElCosteDeUnaPreimagen.aplica
