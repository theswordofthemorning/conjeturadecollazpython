import CodexBSoloElCicloPuedeFingirUnaUve

/- Codex B · R464. Se acota el número de destinos de una muestra en dos mapas. Uno avanza k pasos fijos y otro se detiene en la primera entrada periódica. -/
namespace CodexBCuantosDestinosEnCincoN
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico residuo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


theorem factor {α : Type} {f : ℕ → ℕ} {g : ℕ → α} {U : Finset α}
    (l : ∀ x∈S, g x∈U) (d : ∀ x∈S, ∀ y∈S, g x=g y → f x=f y) :
    #(S.image f)≤#U := by
  classical
  have v : ∀ z, ∃ x, z∈S.image f → x∈S ∧ f x=z := by
    intro z
    by_cases h : z∈S.image f
    · obtain ⟨x,t,e⟩ := mem_image.mp h
      exact ⟨x,fun _=>⟨t,e⟩⟩
    exact ⟨0,fun r=>(h r).elim⟩
  choose r hr using v
  apply card_le_card_of_injOn (fun z=>g (r z)) (fun z h=>l _ (hr z h).1)
  intro x u y t e
  exact (hr x u).2.symm.trans ((d _ (hr x u).1 _ (hr y t).1 e).trans (hr y t).2)

theorem acorta (t : iterar k x = iterar k y) (e : corte x k=corte y k) :
    destino (para k) x=destino (para k) y := by
  obtain ⟨l,_,u⟩ := propiedades x k
  obtain ⟨_,_,v⟩ := propiedades y k
  unfold destino para
  rw [←e] at v ⊢
  rcases u with h|h
  · rwa [h]
  rcases v with g|g
  · rwa [g]
  apply invierte (k:=k-corte x k) h g
  rw [←sumar,←sumar,Nat.add_sub_of_le l,t]

theorem rectos (g : Caja (32^n*a) m n S) (p : ∀ x∈S, ¬Mucho (32^n*a) n x) :
    #(S.image (iterar (5*n)))≤2*(27^n*m) := by
  rw [←card_range (2*(27^n*m))]
  exact factor (g:=fun x=>sitio m n (x-32^n*a))
    (fun _ l=>mem_range.mpr (sitio_menor g p l)) (fun _ u _ t e=>llegan g u t e)

theorem cortos (g : Caja (32^n*a) m n S) (p : ∀ x∈S, ¬Mucho (32^n*a) n x) :
    #(S.image (destino (para (5*n))))≤2*(27^n*m)*(5*n+1) := by
  rw [←card_range (2*(27^n*m)),←card_range (5*n+1),←card_product]
  apply factor (g:=fun x=>(sitio m n (x-32^n*a),corte x (5*n)))
  · intro x h
    exact mem_product.mpr ⟨mem_range.mpr (sitio_menor g p h),
      mem_range.mpr (Nat.lt_succ_of_le (propiedades x _).1)⟩
  intro x u y v e
  obtain ⟨r,s⟩ := Prod.mk.inj e
  exact acorta (llegan g u v r) s

theorem separa (g : Caja (32^n*a) m n S) (f : ℕ → ℕ)
    (t : ∀ C : Finset ℕ, Caja (32^n*a) m n C →
       (∀ x∈C, ¬Mucho (32^n*a) n x) → #(C.image f)≤L) :
    #(S.image f)≤29^n*m+L := by
  classical
  let P := Mucho (32^n*a) n
  have l := alto (C:=S.filter P) (a:=32^n*a) (m:=m) (n:=n)
    (fun x h=>g x (mem_filter.mp h).1) (fun x h=>(mem_filter.mp h).2)
  have v := t (S.filter fun x=>¬P x)
    (fun x h=>g x (mem_filter.mp h).1) (fun x h=>(mem_filter.mp h).2)
  have w := (card_union_le ((S.filter P).image f)
    ((S.filter fun x=>¬P x).image f)).trans (Nat.add_le_add (card_image_le.trans l) v)
  rwa [←image_union,filter_union_filter_not_eq] at w

theorem recta (g : Caja a m n S) : #(S.image (iterar (5*n)))≤3*29^n*(m+1) := by
  have e := separa (traslada g) (iterar (5*n)) (fun _ h l=>rectos h l)
  have t := Nat.mul_le_mul_right (m+1) (Nat.pow_le_pow_left (by decide : 27≤29) n)
  rw [mul_assoc 3]
  omega

theorem primera (g : Caja a m n S) :
    #(S.image (destino (para (5*n))))≤54*29^n*(m+1) :=
  (separa (traslada g) _ (fun _ h l=>cortos h l)).trans (junta_cotas n (m+1))

theorem tempranas (g : Caja a m n S) :
    #(abiertas S (5*n))≤54*29^n*(m+1) :=
  (card_le_card (ultima ..)).trans (primera g)

theorem observadas (g : Caja a m n S) :
    #(salidas S (5*n))≤3*29^n*(m+1) :=
  (card_le_card (ultima ..)).trans (recta g)

end CodexBCuantosDestinosEnCincoN
#print axioms CodexBCuantosDestinosEnCincoN.factor
#print axioms CodexBCuantosDestinosEnCincoN.acorta
#print axioms CodexBCuantosDestinosEnCincoN.rectos
#print axioms CodexBCuantosDestinosEnCincoN.cortos
#print axioms CodexBCuantosDestinosEnCincoN.separa
#print axioms CodexBCuantosDestinosEnCincoN.recta
#print axioms CodexBCuantosDestinosEnCincoN.primera
#print axioms CodexBCuantosDestinosEnCincoN.tempranas
#print axioms CodexBCuantosDestinosEnCincoN.observadas
