import CodexBAvocetasLosLimitesDeCadaRazon

/- Codex B · R1149 · Avocetas. En una misma pareja y con el mismo cociente, dos posiciones compatibles distan menos de diecinueve. Un resto módulo diecinueve decide la posición. -/
namespace CodexBAvocetasDiecinuevePosicionesPorPendiente
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}
open CodexBAvocetasCadaRelojConErrorDeUnaUnidad (Entre Reloj reloj)
open CodexBAvocetasLaRazonEnUnaEscalaComun (Razon causa)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango Ajuste minimo maximo)

theorem corto (h : 0<V) (l : 5*V≤4*U)
    (a : Ajuste B m p q U V) (b : Ajuste B n p q U V) : n<m+19 := by
  by_contra! f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
  have u := a.2
  have v := b.1
  have y : j*V≤j*U := Nat.mul_le_mul_left j (by omega)
  simp only [add_mul] at u v
  omega

theorem indice (h : 0<V) (l : 5*V≤4*U)
    (a : Ajuste B m p q U V) (b : Ajuste B n p q U V) (e : m%19=n%19) : m=n := by
  have u := corto h l a b
  have v := corto h l b a
  omega

theorem resto (e : a%K=b%K) (f : a<b) : a+K≤b := by
  have x := Nat.mod_add_div a K
  have y := Nat.mod_add_div b K
  have w : a/K<b/K := by
    by_contra! u
    have := Nat.mul_le_mul_left K u
    omega
  have u := Nat.mul_le_mul_left K (by omega : a/K+1≤b/K)
  rw [mul_add,mul_one] at u
  omega

theorem alto (e : a%K=b%K) (l : V≤2^i*3^a) (h : 2^i*3^b<3^K*V) : b≤a := by
  by_contra! p
  have r := resto e p
  apply h.not_ge
  calc
    _ ≤ 3^K*(2^i*3^a) := Nat.mul_le_mul_left _ l
    _ = 2^i*3^(a+K) := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) r)

theorem una (l : Rango B K m) (r : Rango B K n) (u : p<q) (v : q≤3) (h : 0<V)
    (a : Ajuste B m p q (2^i*3^x) V) (b : Ajuste B n p q (2^i*3^y) V)
    (e : x%K=y%K) (f : m%19=n%19) : m=n := by
  have g := minimo l.1 l.2.2.1 u v a
  have j := minimo r.1 r.2.2.1 u v b
  have w : x=y := Nat.le_antisymm
    (alto e.symm (by omega) (maximo l v h a)) (alto e (by omega) (maximo r v h b))
  subst y
  exact indice h g a b f

end CodexBAvocetasDiecinuevePosicionesPorPendiente
#print axioms CodexBAvocetasDiecinuevePosicionesPorPendiente.corto
#print axioms CodexBAvocetasDiecinuevePosicionesPorPendiente.indice
#print axioms CodexBAvocetasDiecinuevePosicionesPorPendiente.resto
#print axioms CodexBAvocetasDiecinuevePosicionesPorPendiente.alto
#print axioms CodexBAvocetasDiecinuevePosicionesPorPendiente.una
