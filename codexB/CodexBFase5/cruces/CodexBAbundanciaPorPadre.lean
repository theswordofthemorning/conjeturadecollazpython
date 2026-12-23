import CodexBUnaSubfamiliaPorPadre

/- Codex B · El exponente 3/4 se mantiene dentro de una única
   subfamilia fijada en cada padre. Los viajeros contados en ella
   están todos aislados en la red de las 39 plantillas. -/
namespace CodexBAbundanciaPorPadre
open Salidas (iterar sumar T)
open CodexBArranque (Padre)
open CodexBRedAmpliada (via)
open CodexBUnaSubfamiliaPorPadre (parte paso sirve padre fija)
open CodexBPreimagenesConRelevo (franja pertenece cardinal_entero llega)
open CodexBDestinoFijoDeLasUves (sigue)
open CodexBAisladoDeLasUves (aislado minimo)
open CodexBPresupuestoDeRodeo (Via abre)
open CodexBUmbralDeVentanas (despues)
open CodexBRedPorPrimerCorte (concatena)
open CodexBRedDePlazo (grupo)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDeOmar (Minima)
open CodexBParejasDeSubfamilias (primero)
open Finset
open scoped Classical
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y r c n z N w K : ℕ}

def limite (n N : ℕ) := 2^(n+73)*N
noncomputable def lista (r c z K : ℕ) :=
  (range (K+1)).filter (fun y=>parte r c y ∧ llega y z)

theorem cabeza (p : viajero w) (h : llega w z) (l : z<w) :
    T w%3≠0 ∧ llega (T w) z := by
  have q : T w%3≠0 := by simpa only [iterar] using despues p (by decide : 0<1)
  obtain ⟨i,s,g⟩ := h
  cases i with
  | zero => rw [iterar] at g;omega
  | succ j =>
    rw [iterar] at g
    refine ⟨q,j,fun k u=>?_,g⟩
    rw [←show iterar (k+1) w= iterar k (T w) by rw [iterar]]
    exact s _ (by omega)

theorem uno (p : Padre r) (f : sirve r c n) (h : 2^43*z≤N) (q : w∈franja z N) :
    ∃ y∈lista r c z (limite n N), ∃ j≤n, iterar j (iterar 28 y)=T w := by
  obtain ⟨a,g,l,b⟩ := pertenece q
  obtain ⟨e,t⟩ := cabeza a g (by omega)
  obtain ⟨y,u,v⟩ := f.2 _ e
  have m : y≤limite n N := by
    have a1 := (CodexBSinRadioDeEncuentro.acota 28 y).1
    have a2 : T w≤2*w := by have := (primero a 0).1; have := CodexBEncuentroDieciseis.grande a;omega
    calc
      _ ≤ 2^28*(2^n*(2*(2^44*N))) := a1.trans (Nat.mul_le_mul_left _
        (v.cota.trans (Nat.mul_le_mul_left _ (a2.trans (Nat.mul_le_mul_left _ b)))))
      _ = limite n N := by unfold limite;rw [pow_add];ring
  have s := abre (via (padre p u)) (by decide : 28≤44)
  have d := concatena (s.une v).llega44 t
  obtain ⟨j,k,_,i,_⟩ := v
  exact ⟨y,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le m),u,d⟩,j,k,i⟩

theorem inyecta (p : Padre r) (f : sirve r c n) (h : 2^43*z≤N) :
    #(franja z N)≤#(lista r c z (limite n N))*(n+1) := by
  let s := franja z N
  let t := lista r c z (limite n N)
  let F := fun a : ℕ × ℕ=>iterar a.2 (iterar 28 a.1)
  have q : Set.InjOn T s := by
    intro u a v b e
    have l := (primero (pertenece a).1 0).1
    have g := (primero (pertenece b).1 0).1
    rw [e] at l;omega
  have u : s.image T ⊆ (t ×ˢ range (n+1)).image F := by
    intro v g
    obtain ⟨w,d,rfl⟩ := mem_image.mp g
    obtain ⟨y,m,j,l,e⟩ := uno p f h d
    exact mem_image.mpr ⟨(y,j),mem_product.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le l)⟩,e⟩
  have d := (card_le_card u).trans card_image_le
  rwa [card_image_of_injOn q,card_product,card_range] at d

theorem cantidad (p : Padre r) (f : sirve r c n) (q : z%3≠0) (h : 2^43*z≤N) :
    N^3 ≤ (224000*(n+1)* #(lista r c z (limite n N)))^4*z^3 := by
  apply (cardinal_entero q (N:=N) (by omega)).trans
  rw [mul_assoc (224000:ℕ),mul_comm (n+1)]
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (inyecta p f h)) _)

theorem mayor (p : Padre r) (f : sirve r c n) (q : z%3≠0) (K : ℕ) :
    ∃ y>K, parte r c y ∧ llega y z := by
  let M := (224000*(n+1)*(K+1))^4*z^3
  let N := 2^43*z+M+1
  have l : M<N^3 := by
    have t : 0<N := by unfold N;omega
    exact lt_of_lt_of_le (by unfold N;omega : M<N)
      (by simpa using Nat.pow_le_pow_right t (by decide : 1≤3))
  by_contra! h
  have g : lista r c z (limite n N) ⊆ range (K+1) := by
    intro y d
    obtain ⟨_,u,v⟩ := mem_filter.mp d
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun a=>h y a u v)))
  have b := (card_le_card g).trans (card_range _).le
  exact l.not_ge ((cantidad p f q (N:=N) (by unfold N;omega)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ b) _)))

theorem todos (p : Padre r) : ∃ c<paso, (∀ y, parte r c y → aislado y) ∧
    ∀ x, viajero x → ∀ K, ∃ y>K, parte r c y ∧ Minima y ∧ grupo 44 x y ∧
      ¬CodexBRedDePlazo.minimo 44 y := by
  obtain ⟨c,l,f⟩ := fija p
  refine ⟨c,l,f.1,fun x a K=>?_⟩
  obtain ⟨y,t,u,g⟩ := mayor p f (despues a (by decide : 0<1)) (x+K)
  have d := (CodexBVentanaPorCortes.exacta a (via (padre p u))).mpr
    ⟨_,(abre a (by decide : 1≤44)).llega44,g⟩
  exact ⟨y,by omega,u,minimo (f.1 _ u),d,fun h=>(show x<y by omega).not_ge (h _ (.symm _ _ d))⟩

end CodexBAbundanciaPorPadre
#print axioms CodexBAbundanciaPorPadre.inyecta
#print axioms CodexBAbundanciaPorPadre.cantidad
#print axioms CodexBAbundanciaPorPadre.mayor
#print axioms CodexBAbundanciaPorPadre.todos
