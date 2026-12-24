import CodexBAvocetasBastaMirarLasCopiasCercanas

/- Codex B · R1237 · Avocetas. El término aditivo hasta k lo dan los k bits bajos, y nunca supera la diferencia entre tres y dos elevados a k. -/
namespace CodexBAvocetasElErrorDeLosPrimerosBits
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

theorem diferencia (k i : ℕ) : extra k i+2^k≤3^k := by
  induction k with
  | zero => simp [extra]
  | succ k ih =>
    rw [extra,pow_succ,pow_succ]
    split <;> omega

theorem bajo (k i : ℕ) : palabra k i=palabra k (i%2^k) := by
  have u := CodexBAvocetasTodaPalabraOrdenadaSeRealiza.conserva k (i%2^k) (i/2^k)
  rwa [Nat.mod_add_div] at u

theorem iguales (h : i≡j [MOD 2^r]) (v : k≤r) :
    peso k i=peso k j ∧ extra k i=extra k j := by
  have u : i%2^k=j%2^k := Nat.ModEq.of_dvd (pow_dvd_pow 2 v) h
  have l : palabra k i=palabra k j := by rw [bajo k i,bajo k j,u]
  rw [←longitud,←longitud,←constante,←constante,l]
  exact ⟨rfl,rfl⟩

theorem traslada (h : i≡j [MOD 2^r]) (v : k≤r)
    (e : (x:ℤ)-i=(y:ℤ)-j) : peso k x=peso k y ∧ extra k x=extra k y := by
  have t : x+j=y+i := by omega
  exact iguales (h.symm.add_right_cancel (a:=x) (b:=y) (by rw [t])) v

theorem comienzo (d x : ℕ) (v : k≤d) :
    peso k (x+2^d*3)=peso k x ∧ extra k (x+2^d*3)=extra k x :=
  iguales (r:=d) (by show (x+2^d*3)%2^d=x%2^d;rw [Nat.add_mul_mod_self_left]) v

end CodexBAvocetasElErrorDeLosPrimerosBits
#print axioms CodexBAvocetasElErrorDeLosPrimerosBits.diferencia
#print axioms CodexBAvocetasElErrorDeLosPrimerosBits.bajo
#print axioms CodexBAvocetasElErrorDeLosPrimerosBits.iguales
#print axioms CodexBAvocetasElErrorDeLosPrimerosBits.traslada
#print axioms CodexBAvocetasElErrorDeLosPrimerosBits.comienzo
