import CodexBAvocetasSoloHaceFaltaLaUltimaRama

/- Codex B · R1266 · Avocetas. Para los restos ternarios de una firma se fija la primera altura, con crecimiento de al menos un paso por trito. -/
namespace CodexBAvocetasLaPrimeraAlturaDeCadaResto
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide)
open CodexBAvocetasTodosLosPesosDelSufijo (recorta menor)
open CodexBAvocetasElPesoDeUnAntecesorInterior (corto tope)
open CodexBAvocetasUnaPruebaParaCadaPeso (Visita Cabe caracteriza)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes grande corte abajo)
open CodexBAvocetasSoloHaceFaltaLaUltimaRama (visita pendiente ultima)
open CodexBAvocetasDosRazones (pocos)

noncomputable def primera (y w : ℕ) : ℕ := by
  classical
  exact if h : ∃d, ∃i, Firma d i w y then Nat.find h else 0

noncomputable def altura (y w : ℕ) := primera (y%3^w) w

theorem identifica (r : Origen w (y%3^w) m) : altura y w=m := by
  classical
  have a : ∃d, ∃i, Firma d i w (y%3^w) := ⟨m,(r m).mpr le_rfl⟩
  rw [altura,primera,dite_eq_left a]
  exact le_antisymm (Nat.find_min' a ((r m).mpr le_rfl)) ((r _).mp (Nat.find_spec a))

theorem origen (f : Firma d i w y) (l : u≤w) :
    Origen u (y%3^u) (altura y u) := by
  obtain ⟨m,_,p⟩ := menor f l
  rwa [identifica p]

theorem inicio (r : Nueva d w y) : altura y w=d := by
  obtain ⟨i,f⟩ := r.1
  apply identifica
  rw [Nat.mod_eq_of_lt (limite f)]
  exact (estreno ..).mp r

theorem recorta_resto (l : u≤v) (y : ℕ) : altura (y%3^v) u=altura y u := by
  simp only [altura,Nat.mod_mod_of_dvd y (pow_dvd_pow 3 l)]

theorem crece (f : Firma d i w y) (v : u≤t) (l : t≤w) :
    altura y u+t≤altura y t+u := by
  obtain ⟨j,g⟩ := (origen f l _).mpr le_rfl
  obtain ⟨m,b,r⟩ := menor g v
  rw [Nat.mod_mod_of_dvd y (pow_dvd_pow 3 v)] at r
  rwa [identifica r]

end CodexBAvocetasLaPrimeraAlturaDeCadaResto
#print axioms CodexBAvocetasLaPrimeraAlturaDeCadaResto.identifica
#print axioms CodexBAvocetasLaPrimeraAlturaDeCadaResto.origen
#print axioms CodexBAvocetasLaPrimeraAlturaDeCadaResto.inicio
#print axioms CodexBAvocetasLaPrimeraAlturaDeCadaResto.recorta_resto
#print axioms CodexBAvocetasLaPrimeraAlturaDeCadaResto.crece
