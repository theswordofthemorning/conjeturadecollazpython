import CodexBTechoFisico
import CodexBArbol

/- Codex B · Qué origen sigue encabezando una salida a todos los techos.
   Los cuantificadores del techo y del origen se mantienen separados. -/
namespace CodexBPermanencia
open Salidas IgualdadIdentitaria CodexBIdentidad CodexBEntrada CodexBFila
open CodexBPrimerExceso CodexBTechoFisico CodexBCorrespondencia
variable {x b n y k i : ℕ}

def Permanece (x : ℕ) : Prop := ∀ b, x≤b → Activo b x
def Asocia (n x : ℕ) : Prop := Fila n ∧ SaleDeLista (2*n-1) x

theorem lejos (h : Function.Injective (fun i=>iterar i x)) (b : ℕ) :
    ∃ y, Sale b x y := by
  by_contra! p
  have j := Finset.card_le_card
    (show (Finset.range (b+2)).image (fun i=>iterar i x) ⊆ Finset.range (b+1) from by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (acota p i)))
  rw [Finset.card_image_of_injective _ h,Finset.card_range,Finset.card_range] at j
  omega

theorem persiste (m : Raices.Minimo x) (g : Function.Injective (fun i=>iterar i x)) :
    Permanece x := by
  intro b h
  obtain ⟨y,q⟩ := lejos g b
  refine ⟨y,m.1,h,q,?_⟩
  intro z p l r
  obtain ⟨i,h,_⟩ := hasta q
  obtain ⟨j,k,_⟩ := hasta r
  exact (m.2 _ p (QuinceMenos.encuentro (h.trans k.symm))).not_gt l

theorem tras (l : ∀ k<i, iterar k x≤b) (u : Sale b x y) :
    Sale b (iterar i x) y := by
  induction i generalizing x with
  | zero => exact u
  | succ i ih =>
    have k : x≤b := l 0 (by omega)
    cases u with
    | fuera _ =>omega
    | dentro _ t => exact ih (x:=T x) (fun d g=>l (d+1) (by omega)) t

theorem minimo (a : Permanece x) : Raices.Minimo x := by
  obtain ⟨_,p,_⟩ := a x le_rfl
  refine ⟨p,?_⟩
  intro y hy e
  by_contra! q
  obtain ⟨i,j,f⟩ := (shortcut x y).mp e
  let A := ∑ d ∈ Finset.range i, iterar d x
  let B := ∑ d ∈ Finset.range j, iterar d y
  let b := x + A + B
  have l : ∀ k<i, iterar k x≤b := by
    intro k hk
    have r : iterar k x≤A := Finset.single_le_sum
      (f:=fun d=>iterar d x) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hk)
    unfold b;omega
  have r : ∀ k<j, iterar k y≤b := by
    intro k hk
    have s : iterar k y≤B := Finset.single_le_sum
      (f:=fun d=>iterar d y) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hk)
    unfold b;omega
  obtain ⟨z,_,_,u,h⟩ := a b (by unfold b;omega)
  have v := tras l u
  rw [f] at v
  exact h _ hy q (desde r v)

theorem escapa (a : Permanece x) :
    Function.Injective (fun i=>iterar i x) := by
  rw [←fuga]
  rintro ⟨i,k,e⟩
  obtain ⟨R,l⟩ := CodexBFijo.cota_orbita x e (by omega)
  obtain ⟨z,_,_,q,_⟩ := a (R+x) (by omega)
  obtain ⟨d,r,_⟩ := hasta q
  have s := l d
  have := CodexBPrimerExceso.mayor q
  omega

theorem persiste_iff : Permanece x ↔
    Raices.Minimo x ∧ Function.Injective (fun i=>iterar i x) :=
  ⟨fun a=>⟨minimo a,escapa a⟩,fun ⟨m,h⟩=>persiste m h⟩

theorem misma_falta (p : Admite x) :
    Permanece x ↔ ¬∃ n, Fila n ∧ CodexBFila.mayor n=x := by
  rw [ausente p,persiste_iff]

theorem alta (a : Fila n) : ∃ x, Asocia n x ∧ 3*x+1≤4*n := by
  have h : n%3=1 := a
  obtain ⟨x,u,v⟩ := CodexBTechoFisico.existe (show (2*n-1+1)%6=2 by omega)
  exact ⟨x,⟨a,u⟩,by omega⟩

theorem funcion (h : Asocia n x) (k : Asocia n y) : x=y :=
  unico_por_altura h.2 k.2

theorem inyectiva (h : Asocia n x) (r : Asocia k x) : n=k := by
  have l := una_vez h.2 r.2
  have a : n%3=1 := h.1
  have b : k%3=1 := r.1
  omega

theorem bien (h : Asocia n x) : Admite x ∧ 3*x+1≤4*n := by
  obtain ⟨z,k,g⟩ := alta h.1
  rw [funcion k h] at g
  exact ⟨admisible h.2.1,g⟩

theorem cubre (h : Admite x) :
    (∃ n, Asocia n x) ↔ ¬Permanece x := by
  constructor
  · rintro ⟨n,p,a,g⟩ t
    obtain ⟨_,_,k,_⟩ := a
    exact g (t _ (by omega))
  intro k
  by_contra u
  apply k
  intro b q
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
  clear q
  induction d with
  | zero => exact nace h
  | succ d ih =>
    change Activo (x+d+1) x
    by_contra g
    have r := altura (b:=x+d) (x:=x) ⟨ih,g⟩
    exact u ⟨(x+d+1)/2,by unfold Fila;omega,
      by rw [show 2*((x+d+1)/2)-1=x+d by omega];exact ⟨ih,g⟩⟩

theorem misma_imagen (p : Admite x) :
    (∃ n, Asocia n x) ↔ (∃ n, Fila n ∧ CodexBFila.mayor n=x) := by
  rw [cubre p,misma_falta p,not_not]

theorem activa_iff (p : Admite x) (hx : x≤b) :
    Activo b x ↔ ¬∃ n, 2*n≤b ∧ Asocia n x := by
  constructor
  · rintro r ⟨n,l,_,a,g⟩
    obtain ⟨_,_,u,_⟩ := a
    exact g (activo r (by omega) (by have := p.1;omega))
  intro h
  by_cases t : Permanece x
  · exact t _ hx
  obtain ⟨n,v⟩ := (cubre p).mpr t
  have l : b<2*n := lt_of_not_ge (fun k=>h ⟨_,k,v⟩)
  exact activo v.2.1 hx (by omega)

end CodexBPermanencia

#print axioms CodexBPermanencia.persiste_iff
#print axioms CodexBPermanencia.alta
#print axioms CodexBPermanencia.funcion
#print axioms CodexBPermanencia.inyectiva
#print axioms CodexBPermanencia.bien
#print axioms CodexBPermanencia.misma_imagen
#print axioms CodexBPermanencia.activa_iff
