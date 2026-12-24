import CodexBLosDosRelojesDeLasMarcas

/- Codex B · R367. El tramo completo del mapa tiene dos parejas y dos bandas limpias. Las dos bandas tienen exactamente la misma longitud. -/
namespace CodexBDosHuecosConLaMismaLongitud
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBTresMarcasEnLaPalabra (Hueco Marcas cual central derecha)
open CodexBLosDosRelojesDeLasMarcas (Reloj exacto corto largo lectura)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

theorem limite (g : Marcas (bits x) u v a b c) (e : Primera x k i j)
    (l : b+1≤k) (w : k≤c) : (i=b ∧ j=b+1) ∨ (i=a ∧ j=c-b+a) := by
  have p := g.izq.pos
  have z := g.izq.dist
  have y := g.der.dist
  have t := e.2.1
  by_cases r : i<b
  · obtain ⟨f,s⟩ := central g e.1 (by omega) r (by omega) (paridad.mpr e.2.2.1)
    have q : k≤c-a-1 := by
      by_contra! d
      have h := paridad.mpr e.2.2.1 (c-1-i) (by omega)
      rw [show i+(c-1-i)=c-1 by omega,g.der.final,g.cola _ (by omega) (by omega)] at h
      exact g.der.dif h
    have b₀ := ((lectura (largo g)).2.2 k).mpr ⟨by omega,q⟩
    exact .inr ((orden e b₀ le_rfl).resolve_right (by omega))
  have v₀ := e.1
  have h := derecha g e.1 (by omega) (by omega) t (paridad.mpr e.2.2.1)
  have b₀ := ((lectura (corto g.der)).2.2 k).mpr ⟨l,by omega⟩
  exact .inl ((orden e b₀ le_rfl).resolve_right (by omega))

theorem mapa (g : Marcas (bits x) u v a b c) (l : b+1≤k) (w : k≤c) :
    Primera x k i j ↔ (i=b ∧ j=b+1 ∧ k≤c-b-2) ∨
      (i=a ∧ j=c-b+a ∧ c-b+a≤k ∧ k≤c-a-1) := by
  have t := (lectura (corto g.der)).2.2 k
  have h := (lectura (largo g)).2.2 k
  constructor
  · intro e
    rcases limite g e l w with ⟨r,d⟩|⟨r,d⟩
    · subst i j
      exact .inl ⟨rfl,rfl,(t.mp e).2⟩
    subst i j
    exact .inr ⟨rfl,rfl,h.mp e⟩
  rintro (⟨rfl,rfl,d⟩|⟨rfl,rfl,d⟩)
  · exact t.mpr ⟨l,d⟩
  exact h.mpr d

theorem bandas (g : Marcas (bits x) u v a b c) (l : b+1≤k) (w : k≤c) :
    Separa x k ↔ (c-b-1≤k ∧ k<c-b-1+(a+1)) ∨ (c-a≤k ∧ k<c-a+(a+1)) := by
  have p := g.izq.pos
  have z := g.izq.dist
  have y := g.der.dist
  constructor
  · intro f
    have t : ¬ k≤c-b-2 := fun h=>by
      have s := ((lectura (corto g.der)).2.2 k).mpr ⟨l,h⟩
      exact f _ _ s.1 s.2.1 s.2.2.1
    have u : ¬(c-b+a≤k ∧ k≤c-a-1) := fun h=>by
      have s := ((lectura (largo g)).2.2 k).mpr h
      exact f _ _ s.1 s.2.1 s.2.2.1
    omega
  intro h
  by_contra f
  obtain ⟨i,j,e⟩ := existe f
  have := (mapa g l w).mp e
  omega

theorem dos_cambios (g : Marcas (bits x) u v a b c) (l : b+1≤k) (w : k≤c) :
    Cambio x k ↔ k=b+1 ∨ k=c-b+a := by
  refine ⟨fun h=>?_,?_⟩
  · have := limite g (posicion h) l w
    omega
  rintro (rfl|rfl)
  · exact (lectura (corto g.der)).1
  exact (lectura (largo g)).1

end CodexBDosHuecosConLaMismaLongitud
#print axioms CodexBDosHuecosConLaMismaLongitud.limite
#print axioms CodexBDosHuecosConLaMismaLongitud.mapa
#print axioms CodexBDosHuecosConLaMismaLongitud.bandas
#print axioms CodexBDosHuecosConLaMismaLongitud.dos_cambios
