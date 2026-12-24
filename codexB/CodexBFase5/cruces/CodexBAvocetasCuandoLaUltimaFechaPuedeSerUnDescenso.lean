import CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores

/- Codex B · R1868 · Avocetas. Si la guía suma un impar en la fecha D, dos orígenes hermanos discrepan sobre la existencia de un descenso hasta D y obligan a conservar todos los bits. -/
namespace CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras existe)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta estricto)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base alterna abre entra)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde multiplo divide transforma necesario)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (exacto_cero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)

theorem mejor_cero (n d : ℕ) : Mejor n d 0 ↔ 3^peso d n<2^d := by
  constructor
  · rintro ⟨x,e,v⟩
    simp only [peso,pow_zero,mul_one,one_mul] at v
    rcases v with a|⟨a,b⟩
    · exact a
    rcases Nat.eq_zero_or_pos d with rfl|p
    · simp only [iterar] at e;omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact (distinta i _ a.symm).elim
  intro t
  exact ⟨iterar d n,by rw [iterar],Or.inl (by simpa only [peso,pow_zero,mul_one,one_mul] using t)⟩

theorem baja (n D : ℕ) : Gana n D 0 ↔ ∃d≤D,3^peso d n<2^d := by
  simp [Gana,mejor_cero]

theorem perfil_cero (D : ℕ) : Repite (fun n=>Gana n D 0) (2^D) := by
  intro n
  have t := todo (n:=n) (D:=D) (K:=0) le_rfl le_rfl 1
  rw [vuelta,show cupo 0=0 by decide +kernel,pow_zero,mul_one,mul_one] at t
  exact t

theorem sin_pausa (t : Comun (d+1) K p) (s : ¬Pausa d) : 2^(d+1)∣p := by
  have h : Posible (fun i=>minimo (min i d)) (d+1) := by
    refine ⟨by simp only [Nat.min_eq_left (Nat.zero_le d)];decide +kernel,fun i l=>?_⟩
    by_cases u : i=d
    · subst i;simp
    dsimp only
    rw [min_eq_left (by omega : i≤d),min_eq_left (by omega : i+1≤d)]
    exact siguiente i
  obtain ⟨x,_,a⟩ := realiza h
  obtain ⟨y,_,b⟩ := existe (d+1)
  have l : x≡y [MOD 2^d] := by
    apply mismo_resto
    intro i u
    rw [a i (by omega),b i (by omega),min_eq_left u]
  apply forzoso (perfil_cero _) (pasa t le_rfl (Nat.zero_le _)) l
  · apply (baja ..).mpr
    refine ⟨d+1,le_rfl,?_⟩
    rw [a _ le_rfl,min_eq_right (by omega : d≤d+1)]
    by_contra! r
    have c := minimo_le.mpr r
    rw [uno s] at c
    omega
  intro m
  obtain ⟨i,u,v⟩ := (baja ..).mp m
  rw [b i u] at v
  exact v.not_ge (piso i)

end CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso
#print axioms CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.mejor_cero
#print axioms CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.baja
#print axioms CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.perfil_cero
#print axioms CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.sin_pausa
