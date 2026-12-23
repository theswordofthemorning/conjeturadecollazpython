import CodexBCincoPosiciones

/- Codex B · R190. Un mismo desvío reaparece en los mismos
   lugares relativos de un solo recorrido. Un bloque puede
   ser tan corto como una letra. -/
namespace CodexBDosLetrasQueVuelven
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo mantiene recorta)
open CodexBCincoPorCuatro (cantidad indice finito)
open CodexBInduccionEnCincoLetras
open IgualdadIdentitaria (Identicos Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y b d i j m n N : ℕ}
set_option maxHeartbeats 1400000

def Distintas (x y b : ℕ) := Dibujo x y b ∧ ¬Dibujo x y (b+1)

def Bifurca (w b : ℕ) := ∃ x y d, 0<d ∧ d≤cantidad b ∧ Distintas x y b ∧
  ∀ N, ∃ i, N < i ∧ Dibujo x (U^[i] w) (b+1) ∧ Dibujo y (U^[i+d] w) (b+1)

theorem excluye (h : Bifurca w b) : ¬Estable w b := by
  obtain ⟨x,y,d,l,r,⟨e,g⟩,a⟩ := h
  rintro ⟨N,s⟩
  obtain ⟨i,f,t,u⟩ := a N
  have v : Dibujo (U^[i] w) (U^[i+d] w) b := fun j k=>
    (t j (by omega)).symm.trans ((e j k).trans (u j (by omega)))
  exact g fun j k=>(t j k).trans ((s _ _ f.le (by omega) (by omega) v j k).trans (u j k).symm)

theorem busca (h : ¬Estable w b) (N : ℕ) :
    ∃ i d, N ≤ i ∧ 0<d ∧ d≤cantidad b ∧ Distintas (U^[i] w) (U^[i+d] w) b := by
  have e : ¬Paso w b N := fun f=>h ⟨N,f⟩
  unfold Paso at e
  push Not at e
  obtain ⟨i,j,t,l,u,f,g⟩ := e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  exact ⟨i,d,t,by omega,by omega,f,g⟩

theorem reaparece (p : Sitio w) (h : ¬Estable w b) : Bifurca w b := by
  classical
  choose i d f g r e using busca h
  let c (j : ℕ) := indice (U^[j] w) (b+1)
  let dato (m : ℕ) := ((⟨d m,Nat.lt_succ_of_le (r m)⟩ : Fin (cantidad b+1)),c (i m),c (i m+d m))
  obtain ⟨a,q⟩ := Finite.exists_infinite_fiber dato
  have z := Set.infinite_coe_iff.mp q
  obtain ⟨m,u,_⟩ := z.exists_gt 0
  refine ⟨_,_,_,g m,r m,e m,fun N=>?_⟩
  obtain ⟨n,v,t⟩ := z.exists_gt N
  have k : dato m=dato n := Eq.trans (show dato m=a from u) (Eq.symm (show dato n=a from v))
  have b₀ : d m=d n := congrArg (fun s=>s.1.val) k
  have b₁ : c (i m)=c (i n) := congrArg (fun s=>s.2.1) k
  have b₂ : c (i m+d m)=c (i n+d n) := congrArg (fun s=>s.2.2) k
  refine ⟨i n,t.trans_le (f n),(finito (mantiene p _) (mantiene p _)).mp b₁,?_⟩
  rw [←b₀] at b₂
  exact (finito (mantiene p _) (mantiene p _)).mp b₂

theorem equivalente (p : Sitio w) : Estable w b ↔ ¬Bifurca w b :=
  ⟨fun h e=>excluye e h,fun h=>Classical.byContradiction (fun e=>h (reaparece p e))⟩

theorem excepcion (p : Sitio w) (l : b≤4) : ¬Identicos w 1 ↔ Bifurca w b := by
  rw [←CodexBCincoPosiciones.ventana p l,equivalente p,not_not]

theorem criterio (l : b≤4) : Collatz ↔ ∀ w, Sitio w → ¬Bifurca w b := by
  rw [CodexBCincoPosiciones.todos l]
  exact forall_congr' fun _=>forall_congr' fun p=>equivalente p

theorem fuga (p : Sitio w) :
    (∀ b, Bifurca w b) ↔ Function.Injective (fun i=>U^[i] w) := by
  constructor
  · intro h i j e
    wlog l : i≤j generalizing i j
    · exact (this e.symm (by omega)).symm
    by_contra t
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    apply excluye (h d)
    exact necesaria ⟨i,d,by omega,by omega,by rw [←Function.iterate_add_apply,add_comm];exact e.symm⟩
  intro h b
  apply reaparece p
  intro e
  obtain ⟨i,d,g,_,t⟩ := induccion p e
  rw [←Function.iterate_add_apply] at t
  have := h t
  omega

end CodexBDosLetrasQueVuelven
#print axioms CodexBDosLetrasQueVuelven.excluye
#print axioms CodexBDosLetrasQueVuelven.reaparece
#print axioms CodexBDosLetrasQueVuelven.excepcion
#print axioms CodexBDosLetrasQueVuelven.criterio
#print axioms CodexBDosLetrasQueVuelven.fuga
