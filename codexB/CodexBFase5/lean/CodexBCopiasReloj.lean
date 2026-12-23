import CodexBTresHojas

/- Codex B · Todas las copias que caben en un corte producen a la vez
   destinos distintos al plazo. No hay hipótesis sobre el futuro. -/
namespace CodexBCopiasReloj
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEmpaque CodexBMedidaV CodexBRetrasoV CodexBComparaHojas
variable {s : Finset ℕ} {x y i j n d : ℕ} {a : Finset (ℕ × ℕ)}

def vale (s : Finset ℕ) (n : ℕ) (p : ℕ × ℕ) :=
  p.1∈s ∧ 6*p.2<5*n ∧ apunta p<32^n

def copias (n : ℕ) (s : Finset ℕ) :=
  (s ×ˢ range (5*n+1)).filter (fun p=>6*p.2<5*n ∧ apunta p<32^n)

theorem pide {p : ℕ × ℕ} : p∈copias n s ↔ vale s n p := by
  simp only [copias,mem_filter,mem_product,mem_range,vale]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,by have := h.2.1;omega⟩,h.2⟩⟩

theorem final (h : Hoja x) (e : 6*i<d) :
    iterar d (cadena x i)=iterar (d-6*i) x := by
  have q := despues h i (show 0<d-6*i by omega)
  rwa [Nat.add_sub_of_le e.le] at q

theorem distintos (g : Activas Cancela d s) (h : x∈s) (k : y∈s)
    (l : 6*i<d) (r : 6*j<d)
    (e : iterar d (cadena x i)=iterar d (cadena y j)) : x=y ∧ i=j := by
  rw [final (g.2 x h).1 l,final (g.2 y k).1 r] at e
  obtain ⟨t,b⟩ := (equiv (fun z p=>(g.2 z p).1)).mp g.1 x h y k _
    (Nat.sub_le _ _) _ (Nat.sub_le _ _) e
  exact ⟨t,by omega⟩

theorem inyecta (g : Activas Cancela (5*n) s) :
    Set.InjOn (fun p=>iterar (5*n) (apunta p)) ↑(copias n s) := by
  rintro ⟨x,i⟩ h ⟨y,j⟩ k e
  obtain ⟨u,l,_⟩ := pide.mp h
  obtain ⟨v,t,_⟩ := pide.mp k
  obtain ⟨p,q⟩ := distintos g u v l t e
  exact Prod.ext p q

theorem lista (g : Activas Cancela (5*n) s) :
    Apta (Activas Reloj) n ((copias n s).image apunta) := by
  have h (z : ℕ) (t : z∈(copias n s).image apunta) :
      Hoja z ∧ 2< iterar (5*n) z ∧ z<32^n := by
    obtain ⟨⟨x,i⟩,q,rfl⟩ := mem_image.mp t
    obtain ⟨p,l,b⟩ := pide.mp q
    obtain ⟨u,v⟩ := g.2 _ p
    refine ⟨CodexBHojaV.hojas u i,?_,b⟩
    change 2< iterar _ (cadena x i)
    rw [final u l]
    exact CodexBReglasHojas.atras v (Nat.sub_le _ _)
  refine ⟨fun x p=>⟨?_,(h x p).2.2⟩,?_,fun x p=>⟨(h x p).1,(h x p).2.1⟩⟩
  · have u := (h x p).1
    unfold Hoja at u
    omega
  intro x p y q e
  obtain ⟨a,r,rfl⟩ := mem_image.mp p
  obtain ⟨b,t,rfl⟩ := mem_image.mp q
  exact congrArg apunta (inyecta g r t e)

theorem inferior (g : Activas Cancela (5*n) s) :
    (∑ p∈copias n s, peso p.1*(1/64:ℝ)^p.2)≤maximo (Activas Reloj) peso n := by
  apply le_trans _ (domina peso (lista g))
  unfold valor
  rw [sum_image]
  · exact le_of_eq (sum_congr rfl (fun p _=>(geometrica p.1 p.2).symm))
  exact fun _ h _ t e=>inyecta g h t (congrArg (iterar _) e)

end CodexBCopiasReloj

#print axioms CodexBCopiasReloj.distintos
#print axioms CodexBCopiasReloj.lista
#print axioms CodexBCopiasReloj.inferior

