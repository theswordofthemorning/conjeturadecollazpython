import CodexBAvocetasLaDistanciaQuePermiteUnaCita

/- Codex B · R1112 · Avocetas. Con la misma distancia reflejada, la igualdad de dos relojes se conserva al cambiar la escala por otra de igual resto binario. -/
namespace CodexBAvocetasLaSegundaCoordenadaDeLaTabla
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)
open CodexBAvocetasLaDistanciaQuePermiteUnaCita (separa necesaria corta)

theorem alza (a x b : ℕ) : extra a (x+2^a*b)=extra a x := by
  have u := (adicion a (x+2^a*b)).1
  rw [(alzar ..).1,(alzar ..).2] at u
  nlinarith only [u,(adicion a x).1]

theorem reduce (a x : ℕ) :
    peso a x=peso a (x%2^a) ∧ extra a x=extra a (x%2^a) := by
  have p := (alzar a (x%2^a) (x/2^a)).2
  have q := alza a (x%2^a) (x/2^a)
  rw [Nat.mod_add_div] at p q
  exact ⟨p,q⟩

theorem codigos (A : a≤t) (g : k≤m) (h : k≤n) (l : m ≡ n [MOD 2^t]) (p : ℕ) :
    factor t a m k p=factor t a n k p ∧ resto t a m k p=resto t a n k p := by
  have b : lista m k p ≡ lista n k p [MOD 2^a] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl k)
    rw [completa g,completa h]
    exact (Nat.ModEq.of_dvd (pow_dvd_pow (2 : ℕ) A) l).mul_right _
  change lista m k p%2^a=lista n k p%2^a at b
  unfold factor resto
  rw [(reduce a (lista m k p)).1,(reduce a (lista m k p)).2,
    (reduce a (lista n k p)).1,(reduce a (lista n k p)).2,b]
  exact ⟨rfl,rfl⟩

theorem compara (A : a≤t) (B : b≤t) (g : 3^t*(k+1)≤m) (h : 3^t*(k+1)≤n)
    (l : m ≡ n [MOD 2^t]) (p q : ℕ) :
    iterar a (lista m k p)=iterar b (lista m k q) ↔
      iterar a (lista n k p)=iterar b (lista n k q) := by
  have u := codigos A (cabe g) (cabe h) l p
  have v := codigos B (cabe g) (cabe h) l q
  rw [separa A B g,separa A B h,u.1,u.2,v.1,v.2]

theorem reuniones (g : 3^t*(k+1)≤m) (h : 3^t*(k+1)≤n) (l : m ≡ n [MOD 2^t]) (p q : ℕ) :
    Cita t (lista m k p) (lista m k q) ↔ Cita t (lista n k p) (lista n k q) := by
  constructor <;> rintro ⟨a,A,b,B,e⟩
  · exact ⟨a,A,b,B,(compara A B g h l p q).mp e⟩
  exact ⟨a,A,b,B,(compara A B g h l p q).mpr e⟩

end CodexBAvocetasLaSegundaCoordenadaDeLaTabla
#print axioms CodexBAvocetasLaSegundaCoordenadaDeLaTabla.alza
#print axioms CodexBAvocetasLaSegundaCoordenadaDeLaTabla.reduce
#print axioms CodexBAvocetasLaSegundaCoordenadaDeLaTabla.codigos
#print axioms CodexBAvocetasLaSegundaCoordenadaDeLaTabla.compara
#print axioms CodexBAvocetasLaSegundaCoordenadaDeLaTabla.reuniones
