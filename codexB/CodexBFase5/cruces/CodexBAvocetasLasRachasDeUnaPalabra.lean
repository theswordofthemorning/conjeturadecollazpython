import CodexBAvocetasAcortarLasRachasDePasosImpares

/- Codex B · R1231 · Avocetas. Una palabra con s pasos pares se especifica mediante las s+1 longitudes de sus rachas de pasos impares, algunas de las cuales pueden ser cero. -/
namespace CodexBAvocetasLasRachasDeUnaPalabra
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

def arma (F : ℕ → ℕ) : ℕ → List ℕ
| 0 => replicate (F 0) 0
| s+1 => replicate (F (s+1)) (s+1) ++ arma F s

theorem separa_mayor (g : orden (p+1) l₁) :
    ∃n r, l₁=replicate n (p+1)++r ∧ orden p r := by
  induction l₁ with
  | nil => exact ⟨0,[],rfl,trivial⟩
  | cons a l ih =>
    rw [orden] at g
    rcases Nat.eq_or_lt_of_le g.1 with h|h
    · subst a
      obtain ⟨n,r,t,v⟩ := ih g.2
      exact ⟨n+1,r,by rw [List.replicate_succ,List.cons_append,t],v⟩
    exact ⟨0,_,rfl,by rw [orden];exact ⟨by omega,g.2⟩⟩

theorem ceros (g : orden 0 l₁) : l₁=replicate l₁.length 0 := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    rw [orden] at g
    have t := g.1
    have h : a=0 := by omega
    subst a
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons 0) (ih g.2)

theorem coincide (g : ∀a≤p, F₀ a=F₁ a) : arma F₀ p=arma F₁ p := by
  induction p with
  | zero => rw [arma,arma,g 0 le_rfl]
  | succ p ih =>
    rw [arma,arma,g _ le_rfl,ih (fun a l=>g a (by omega))]

theorem presenta (g : orden s l₁) : ∃F, l₁=arma F s := by
  induction s generalizing l₁ with
  | zero => exact ⟨fun _=>l₁.length,ceros g⟩
  | succ s ih =>
    obtain ⟨n,r,t,v⟩ := separa_mayor g
    obtain ⟨F,e⟩ := ih v
    let G := fun a=>if a=s+1 then n else F a
    have h : arma G s=arma F s := coincide (by intro a l;unfold G;rw [ite_eq_right (by omega)])
    exact ⟨G,by rw [t,arma,h,show G (s+1)=n by simp [G],e]⟩

theorem pega (g : orden a l₁) (n : ℕ) : orden a (replicate n a++l₁) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,orden]
    exact ⟨le_rfl,ih⟩

theorem correcta (F : ℕ → ℕ) (s : ℕ) : orden s (arma F s) := by
  induction s with
  | zero => exact orden_repite le_rfl _
  | succ s ih =>
    rw [arma]
    exact pega (reduce ih (by omega)) _

end CodexBAvocetasLasRachasDeUnaPalabra
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.separa_mayor
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.ceros
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.coincide
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.presenta
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.pega
#print axioms CodexBAvocetasLasRachasDeUnaPalabra.correcta
