import CodexBAvocetasLasRachasDeUnaPalabra

/- Codex B · R1232 · Avocetas. Al truncar por separado todas las longitudes en (s+1)^2 se conserva cada estado final de la búsqueda de copias. -/
namespace CodexBAvocetasElRecorteSimultaneoDeLasRachas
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

def trunca (s : ℕ) (F : ℕ → ℕ) (a : ℕ) := min (F a) (tope s)

theorem largo (s t : ℕ) (F : ℕ → ℕ) :
    (arma (trunca s F) t).length≤(t+1)*tope s := by
  induction t with
  | zero =>
    rw [arma,List.length_replicate,zero_add,one_mul]
    exact min_le_right _ _
  | succ t ih =>
    rw [arma,List.length_append,List.length_replicate,Nat.succ_mul (t+1) (tope s),
      add_comm ((t+1)*tope s)]
    exact Nat.add_le_add (min_le_right _ _) ih

theorem vacia (s t : ℕ) (F : ℕ → ℕ) :
    arma (trunca s F) t=[] ↔ arma F t=[] := by
  have h : 0<tope s := by unfold tope;positivity
  induction t with
  | zero =>
    rw [arma,arma,←List.length_eq_zero_iff,←List.length_eq_zero_iff (l:=replicate (F 0) 0),
      List.length_replicate,List.length_replicate,trunca]
    omega
  | succ t ih =>
    rw [arma,arma,List.append_eq_nil_iff,List.append_eq_nil_iff]
    refine and_congr ?_ ih
    ·
      rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff (l:=replicate (F (t+1)) (t+1)),
        List.length_replicate,List.length_replicate,trunca]
      omega

theorem rutas (u : t≤s) (v : p≤s) (b : Cabe s c₀) (F : ℕ → ℕ) :
    Ruta (arma F t) p c₀ q c₁ ↔ Ruta (arma (trunca s F) t) p c₀ q c₁ := by
  induction t generalizing p c₀ with
  | zero => exact conserva u v b
  | succ t ih =>
    rw [arma,arma,concatena,concatena]
    constructor
    · rintro ⟨r,c,l,h⟩
      have g := (fin_menor l).trans v
      have f := limita (orden_repite u _) v b l
      exact ⟨r,c,(conserva u v b).mp l,(ih (by omega) g f).mp h⟩
    rintro ⟨r,c,l,h⟩
    have g := (fin_menor l).trans v
    have f := limita (orden_repite u _) v b l
    exact ⟨r,c,(conserva u v b).mpr l,(ih (by omega) g f).mpr h⟩

theorem corta (g : orden s l₁) :
    ∃r, orden s r ∧ r.length≤(s+1)^3 ∧ (r=[] ↔ l₁=[]) ∧
      ∀q c, Ruta l₁ s 0 q c ↔ Ruta r s 0 q c := by
  obtain ⟨F,rfl⟩ := presenta g
  have h : (s+1)^3=(s+1)*tope s := by unfold tope;ring
  exact ⟨arma (trunca s F) s,correcta _ _,by rw [h];exact largo s s F,vacia s s F,
    fun _ _=>rutas le_rfl le_rfl (inicial s) F⟩

end CodexBAvocetasElRecorteSimultaneoDeLasRachas
#print axioms CodexBAvocetasElRecorteSimultaneoDeLasRachas.largo
#print axioms CodexBAvocetasElRecorteSimultaneoDeLasRachas.vacia
#print axioms CodexBAvocetasElRecorteSimultaneoDeLasRachas.rutas
#print axioms CodexBAvocetasElRecorteSimultaneoDeLasRachas.corta
