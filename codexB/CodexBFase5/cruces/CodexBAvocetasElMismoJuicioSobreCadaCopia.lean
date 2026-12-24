import CodexBAvocetasLosDatosFinitosDelIndice

/- Codex B · R1241 · Avocetas. A igualdad de datos binarios, cada desplazamiento compartido tiene el mismo veredicto de resistencia incluso si cambia la altura. -/
namespace CodexBAvocetasElMismoJuicioSobreCadaCopia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)
open CodexBAvocetasLasCotasDelComparador (Cabe inicial cabe acotado entre parcial)
open CodexBAvocetasLaFirmaDelSufijo (Paso elige sube)
open CodexBAvocetasTodaPalabraOrdenadaSeRealiza (Realiza existe)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (retira)
open CodexBAvocetasLaUnicidadDeCadaPalabra (firma original misma unica una prueba)
open CodexBAvocetasElUltimoEstadoRecuerdaLaParidad (fin ultima)
open CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma (Ruta lectura_ruta misma_longitud fin_menor limita)
open CodexBAvocetasLasCopiasEnElEstadoFinal (estados localiza nueva)
open List (replicate)
open CodexBAvocetasConcatenarLasRutasDeCopias (concatena separa orden_repite)
open CodexBAvocetasSiNoBajaLaSegundaLetra (fijo punto bucle diferencia entra)
open CodexBAvocetasUnaRachaObligaAlBucle (estatico elige_largo)
open CodexBAvocetasAcortarLasRachasDePasosImpares (tope conserva)
variable {F₀ F₁ : ℕ → ℕ}
open CodexBAvocetasLasRachasDeUnaPalabra (arma presenta correcta)
open CodexBAvocetasElRecorteSimultaneoDeLasRachas (trunca rutas corta)
open CodexBAvocetasElPerfilDeTodasLasCopias (Perfil ruta lugares inicio ambos impares)
open CodexBAvocetasUnRepresentanteDeAlturaAcotada (representa)
open CodexBAvocetasLasTresVecesDelNumeroDePares (Corta resiste)
open CodexBAvocetasBastaMirarLasCopiasCercanas (Local limitado criterio)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia traslada comienzo)
open CodexBAvocetasUnConjuntoFinitoDeUmbrales (limiteS umbral ajuste alto acota)
open CodexBAvocetasLeerElUmbralBitABit (Limite Tabla tabla avanza lectura_tabla)
open CodexBAvocetasLosDatosFinitosDelIndice (Dato dato compara extrae)

theorem corto (h : dato s d i=dato s e j) (u : k≤d) (v : k≤3*s)
    (g : Cabe s c₀) (a : c₀=(x:ℤ)-i) (b : c₀=(y:ℤ)-j) :
    k≤e ∧ (2^d≤ iterar k (x+2^d*3) ↔ 2^e≤ iterar k (y+2^e*3)) := by
  obtain ⟨l,r,t⟩ := extrae h
  have m : k≤e := by omega
  obtain ⟨f,z⟩ := traslada r v (a.symm.trans b)
  have c := compara v ((pocos k x).trans v) (acota v g x) t
  refine ⟨m,?_⟩
  have r : ajuste k y c₀=ajuste k x c₀ := by unfold ajuste;rw [f,z]
  rw [alto u a,alto m b,←f,r]
  exact c

theorem todas (h : dato s d i=dato s e j) (g : Cabe s c₀)
    (a : c₀=(x:ℤ)-i) (b : c₀=(y:ℤ)-j) : Corta s d x ↔ Corta s e y := by
  constructor
  · intro r k u v
    obtain ⟨l,w⟩ := corto h.symm u v g b a
    exact w.mpr (r k l v)
  intro r k u v
  obtain ⟨l,w⟩ := corto h u v g a b
  exact w.mpr (r k l v)

theorem copia (f : Firma d i w z)
    (a : d-w=s) (b : e-u=s) (h : dato s d i=dato s e j)
    (p : Firma d x w z) (l : Firma e y u t) (v : (x:ℤ)-i=(y:ℤ)-j) :
    Resiste d x ↔ Resiste e y := by
  have c := limitado f a (q:=fin (d-w) (palabra d x)) (c₀:=(x:ℤ)-i) ⟨x,p,rfl,rfl⟩
  have r : pares d x≤s := by rw [pares,p.cuenta,a]
  have r' : pares e y≤s := by rw [pares,l.cuenta,b]
  rw [resiste r,resiste r']
  exact todas h c rfl v

end CodexBAvocetasElMismoJuicioSobreCadaCopia
#print axioms CodexBAvocetasElMismoJuicioSobreCadaCopia.corto
#print axioms CodexBAvocetasElMismoJuicioSobreCadaCopia.todas
#print axioms CodexBAvocetasElMismoJuicioSobreCadaCopia.copia
