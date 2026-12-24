import CodexBAvocetasOchentaPasosParaLaBase

/- Codex B · R1170 · Avocetas. Basta que las dos ramas altas se reúnan entre sí o que cada una llegue a alguna rama baja. No es necesario que las dos bajas elegidas sean distintas. -/
namespace CodexBAvocetasCadaRamaAltaTieneCompania
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasSeDuplicaLaFranja (Tramo amplio)
open CodexBAvocetasLaInduccionPorAlturas (Pares tiempo duplica)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto)

def Altas (q : ℕ) : Regla := fun a b c d=>
  Cita q c d ∨ ((Cita q c a ∨ Cita q c b) ∧ (Cita q d a ∨ Cita q d b))

def Una (q : ℕ) : Regla := fun _ _ c d=>Cita q c d

theorem cambia (l : Cita q x y) : Cita q y x := by
  obtain ⟨i,r,j,s,h⟩ := l
  exact ⟨j,s,i,r,h.symm⟩

theorem avanza (l : Cita q x y) : Cita q (T x) (T y) := by
  obtain ⟨i,r,j,s,h⟩ := l
  have a (n z : ℕ) : iterar n (T z)=T (iterar n z) := by
    rw [←CodexBAvocetasOchentaPasosParaLaBase.uno,add_comm,sumar]
    rfl
  exact ⟨i,r,j,s,by rw [a,a,h]⟩

theorem estable (q : ℕ) : Estable (Altas q) := by
  intro a b c d e
  exact e.imp avanza (fun z=>⟨z.1.imp avanza avanza,z.2.imp avanza avanza⟩)

theorem hereda (q : ℕ) : Tres (Altas q) Final q := by
  intro t a b c d f p h
  rcases f with l|⟨u,v⟩
  · exact ⟨fun w=>contacto w l,fun w=>contacto w (cambia l)⟩
  exact ⟨fun _=>u.elim (contacto p) (contacto h),fun _=>v.elim (contacto p) (contacto h)⟩

theorem debilita (l : Nivel (Una q) S) : Nivel (Altas q) S :=
  fun x u v=>Or.inl (l x u v)

theorem transfiere (l : Nivel (Altas q) (2^d)) (p : 1≤q) :
    Tramo Final (2^(d+1)) (tiempo d q 80) :=
  duplica (estable q) l (hereda q) creciente (pares p) inicial

end CodexBAvocetasCadaRamaAltaTieneCompania
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.cambia
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.avanza
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.estable
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.hereda
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.debilita
#print axioms CodexBAvocetasCadaRamaAltaTieneCompania.transfiere
