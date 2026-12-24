import CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho

/- Codex B · R1903 · Avocetas. La fase de la rama inversa tras dos pasos está entre uno incluido y tres medios excluido. Cada peso queda fijado por la fase. -/
namespace CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde preparados)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo)
open CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival (anterior presion reloj filtra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}

def escala (L : ℕ) := factor L (inferior L)
def Franja (α : ℚ) (L n : ℕ) := 1≤α ∧ α<3/2 ∧
  ∀i≤L,inversa i n≤α ∧ α<3*inversa i n

theorem limites (L : ℕ) : 1≤escala L ∧ escala L<3 := by
  rw [escala,factor,one_le_div (by positivity),div_lt_iff₀ (by positivity),mul_comm]
  have h := bajo L
  rw [pow_succ] at h
  exact_mod_cast h

theorem entra_en_franja (h : Activa (L+1)) : escala L<3/2 := by
  have a := (piso (L+1)).lt_of_ne (distinta L _)
  rw [preparados h,pow_succ,pow_succ] at a
  rw [escala,factor,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm (3:ℚ)]
  exact_mod_cast a

theorem parte (w : ∀i≤L,peso i n=perfil L i) (t : i≤L) :
    inversa i n≤escala L ∧ escala L<3*inversa i n := by
  have e : inversa i n*escala (L-i)=escala L := by
    change factor i (peso i n)*factor (L-i) (inferior (L-i))=factor L (inferior L)
    rw [←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,
      Nat.add_sub_of_le t,w i t,perfil,Nat.sub_add_cancel (orden (Nat.sub_le ..))]
  rw [←e,mul_comm (3:ℚ)]
  exact ⟨le_mul_of_one_le_right (positiva ..).le (limites _).1,
    mul_lt_mul_of_pos_left (limites _).2 (positiva ..)⟩

theorem coincide (w : ∀i≤L,peso i n=perfil L i) (h : Activa (L+1)) :
    Franja (escala L) L n :=
  ⟨(limites L).1,entra_en_franja h,fun _ t=>parte w t⟩

end CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil
#print axioms CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.limites
#print axioms CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.entra_en_franja
#print axioms CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.parte
#print axioms CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.coincide
