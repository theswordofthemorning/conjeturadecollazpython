import CodexBLosTresLugaresDeUnaCandidata

/- Codex B · R481. Toda candidata de una subfamilia se realiza con dos viajeros distintos antes de un límite de tiempo independiente del vértice. -/
namespace CodexBElMapaUniversalDeUnaSubfamilia
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBAUnaHoraTodosLosDestinos (Banda espera hora prepara todos siguiente unidad viaja rango)
open CodexBContarAristasEnLugarDeParejas (es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos sale)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas Sitio Dentro impar pares terna fuerza viajan)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Pareja (a b h x y : ℕ) := Banda a b h x ∧ Banda a b h y ∧ x≠y
def Visible (a b h z k : ℕ) := ∃ x y, Pareja a b h x y ∧ z∈candidatos {x,y} k

theorem dentro (u : Pareja a b h x y) : Dentro a b h {x,y} := by
  intro z t
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact u.1
  exact u.2.1

theorem sincrona (p : DosRamas z) (l : hora a b h≤k) :
    ∃ x y, Pareja a b h x y ∧ iterar k x=2*z ∧ iterar k y=2*z/3 ∧
      peso k x=peso (D b) a+1 ∧ peso k y=peso (D b) a+1 := by
  obtain ⟨_,u,v,_,f⟩ := terna p
  obtain ⟨i,t,c⟩ := todos a b h u l
  obtain ⟨j,r,w⟩ := todos a b h v l
  exact ⟨_,_,⟨⟨i,rfl⟩,⟨j,rfl⟩,fun e=>f (t.symm.trans ((congrArg (iterar k) e).trans r))⟩,
    t,r,c,w⟩

theorem dos (p : DosRamas z) (l : hora a b h<k) : Visible a b h z k := by
  obtain ⟨x,y,v,f,g,_,_⟩ := sincrona p (le_refl (hora a b h))
  obtain ⟨_,_,_,r,t⟩ := terna p
  exact ⟨x,y,v,mem_union_right _ (es_bifurca.mpr ⟨_,sale.mpr ⟨x,by simp,_,l,f⟩,_,
    sale.mpr ⟨y,by simp,_,l,g⟩,t,pares z,r⟩)⟩

theorem otra (a b h x : ℕ) (u : z%3≠0) :
    ∃ y, Banda a b h y ∧ x≠y ∧ ∃ i≤hora a b h+1, iterar i y=2*z := by
  have t : (2*z)%3≠0 := by omega
  obtain ⟨n,r,_⟩ := todos a b h t (le_refl (hora a b h))
  by_cases f : x=alza a b h n
  · obtain ⟨m,l,_⟩ := todos a b h t (Nat.le_succ (hora a b h))
    refine ⟨_,⟨m,rfl⟩,?_,_,le_rfl,l⟩
    intro e
    rw [←e,f,paso,r,pares] at l
    omega
  exact ⟨_,⟨n,rfl⟩,f,_,Nat.le_succ _,r⟩

theorem realiza (p : viajero a) (s : Sitio a b h z) (l : hora a b h+2≤k) :
    Visible a b h z k := by
  rcases s with r|⟨v,u⟩|⟨x,v,_,rfl⟩
  · exact dos r (by omega)
  · obtain ⟨y,g,d,i,r,e⟩ := otra a b h z u
    exact ⟨z,y,⟨v,g,d⟩,mem_union_left _ (mem_inter.mpr ⟨by simp,mem_image.mpr
      ⟨_,sale.mpr ⟨y,by simp,i,by omega,e⟩,pares z⟩⟩)⟩
  have w := viaja p v
  have u : T x%3≠0 := by rw [(CodexBCopiaSimultanea.impar w).2.2.1];decide
  obtain ⟨y,g,d,i,r,e⟩ := otra a b h x u
  have b₁ := impar w
  exact ⟨x,y,⟨v,g,d⟩,mem_union_right _ (es_bifurca.mpr ⟨x,sale.mpr
    ⟨x,by simp,0,by omega,by rw [iterar]⟩,_,sale.mpr
    ⟨y,by simp,i,by omega,e⟩,by omega,rfl,pares _⟩)⟩

theorem exacto (p : viajero a) (l : hora a b h+2≤k) :
    Visible a b h z k ↔ Sitio a b h z := by
  refine ⟨?_,fun s=>realiza p s l⟩
  rintro ⟨x,y,g,u⟩
  exact CodexBLosTresLugaresDeUnaCandidata.solo p (dentro g) u

end CodexBElMapaUniversalDeUnaSubfamilia
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.dentro
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.sincrona
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.dos
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.otra
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.realiza
#print axioms CodexBElMapaUniversalDeUnaSubfamilia.exacto
