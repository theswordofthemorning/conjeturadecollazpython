import CodexBAvocetasElPerfilDeTodasLasCopias

/- Codex B · R1234 · Avocetas. Para cada número s de pasos pares, todos los perfiles de copias de peso positivo aparecen ya a más tardar en la altura s+(s+1)^3. Se conserva la primera aparición. -/
namespace CodexBAvocetasUnRepresentanteDeAlturaAcotada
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

theorem representa (f : Firma d i w y) (p : 0<w) (t : d-w=s) :
    ∃u, 0<u ∧ u≤(s+1)^3 ∧ ∃j z, Firma (s+u) j u z ∧
      Perfil d i w y=Perfil (s+u) j u z := by
  have o := ordenada d i
  rw [pares,f.cuenta,t] at o
  obtain ⟨r,v,l,n,g⟩ := corta o
  obtain ⟨j,b⟩ := existe v
  have h := firma b
  have a : 0<r.length := by
    by_contra! u
    have k := n.mp (List.length_eq_zero_iff.mp (by omega))
    have e := longitud d i
    rw [k,List.length_nil,f.cuenta] at e
    omega
  refine ⟨r.length,a,l,j,_,h,?_⟩
  funext q c
  apply propext
  rw [ruta f,ruta h,t,Nat.add_sub_cancel,b.2]
  exact g q c

theorem copia (f : Firma d i w y) (p : 0<w) (t : d-w=s) :
    ∃u, 0<u ∧ u≤(s+1)^3 ∧ ∃j z, Firma (s+u) j u z ∧
      (Nueva d w y ↔ Nueva (s+u) u z) ∧
      (i%2=1 ↔ j%2=1) ∧
      ∀c : ℤ, (∃m, Firma d m w y ∧ c=(m:ℤ)-i) ↔
        ∃m, Firma (s+u) m u z ∧ c=(m:ℤ)-j := by
  obtain ⟨u,a,l,j,z,h,e⟩ := representa f p t
  refine ⟨u,a,l,j,z,h,ambos f h p a e,?_,fun c=>?_⟩
  · rw [impares f p,impares h a,e]
  rw [←lugares,←lugares,e]

theorem rebaja (f : Firma d i w y) (p : 0<w) (t : d-w=s)
    (l : s+(s+1)^3<d) : ∃h<d, ∃j u z, Firma h j u z ∧ 0<u ∧ h-u=s ∧
      Perfil d i w y=Perfil h j u z := by
  obtain ⟨u,a,b,j,z,h,e⟩ := representa f p t
  exact ⟨s+u,by omega,j,u,z,h,a,by omega,e⟩

end CodexBAvocetasUnRepresentanteDeAlturaAcotada
#print axioms CodexBAvocetasUnRepresentanteDeAlturaAcotada.representa
#print axioms CodexBAvocetasUnRepresentanteDeAlturaAcotada.copia
#print axioms CodexBAvocetasUnRepresentanteDeAlturaAcotada.rebaja
