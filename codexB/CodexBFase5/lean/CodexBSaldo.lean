import CodexBFranjas

/- Codex B · Contadores exactos en cada techo. Las fechas de ingreso y
   egreso son fijas. Las etiquetas que salen distinguen órbitas. -/
namespace CodexBSaldo
open Salidas CodexBFila CodexBPrimerExceso CodexBTechoFisico CodexBFinito
open CodexBPermanencia
variable {x b m n k z : ℕ}

def lista (b : ℕ) := (Finset.range (b+1)).filter (Activo b)

theorem mem : x ∈ lista b ↔ Activo b x := by
  rw [lista,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun a=>by obtain ⟨y,j,l,t⟩:=a;exact ⟨by omega,y,j,l,t⟩⟩

theorem acotado (k : Activo b x) : x≤b := by
  obtain ⟨_,_,l,_⟩:=k
  exact l

theorem agrega (h : (b+1)%6=1 ∨ (b+1)%6=3) :
    lista (b+1)=insert (b+1) (lista b) := by
  ext x
  rw [Finset.mem_insert,mem,mem]
  constructor
  · intro a
    have := acotado a
    by_cases p : x=b+1
    · exact Or.inl p
    exact Or.inr (activo a (by omega) (by omega))
  rintro (rfl|a)
  · exact nace (by unfold Admite;omega)
  by_contra p
  have s : SaleDeLista b x := ⟨a,p⟩
  have := altura s
  omega

theorem quita (h : SaleDeLista b z) : lista (b+1)=(lista b).erase z := by
  have u := altura h
  ext x
  rw [Finset.mem_erase,mem,mem]
  constructor
  · intro a
    have p := admisible a
    have k := acotado a
    unfold Admite at p
    exact ⟨fun e=>h.2 (e ▸ a),activo a (by omega) (by omega)⟩
  rintro ⟨n,q⟩
  by_contra w
  exact n (unico_por_altura ⟨q,w⟩ h)

theorem queda (h : (b+1)%6≠1) (k : (b+1)%6≠2) (r : (b+1)%6≠3) :
    lista (b+1)=lista b := by
  ext x
  rw [mem,mem]
  constructor
  · intro a
    have p := admisible a
    unfold Admite at p
    have := acotado a
    exact activo a (by omega) (by omega)
  intro a
  by_contra p
  exact k (altura ⟨a,p⟩)

theorem salir (k : ℕ) : SaleDeLista (6*k+1) (G (3*k+1)) := by
  have h := (asociado (by unfold Fila;omega : Fila (3*k+1))).2
  rwa [show 2*(3*k+1)-1=6*k+1 by omega] at h

theorem bloque (k : ℕ) : lista (6*(k+1)) =
    insert (6*k+3) ((insert (6*k+1) (lista (6*k))).erase (G (3*k+1))) := by
  rw [show 6*(k+1)=6*k+5+1 by omega,queda (by omega) (by omega) (by omega)]
  change lista (6*k+4+1)=_
  rw [queda (by omega) (by omega) (by omega)]
  change lista (6*k+3+1)=_
  rw [queda (by omega) (by omega) (by omega)]
  change lista (6*k+2+1)=_
  rw [agrega (by omega)]
  change insert (6*k+3) (lista (6*k+1+1))=_
  rw [quita (salir k),agrega (by omega)]

theorem saldo (b : ℕ) :
    (lista b).card + (b+4)/6 = (b+5)/6 + (b+3)/6 := by
  induction b with
  | zero =>
    have v : lista 0=∅ := by
      ext x
      simp only [mem,Finset.notMem_empty,iff_false]
      rintro ⟨_,p,h,_⟩
      omega
    rw [v,Finset.card_empty]
  | succ b ih =>
    by_cases h : (b+1)%6=1 ∨ (b+1)%6=3
    · have f : b+1 ∉ lista b := fun p=>by have := acotado (mem.mp p);omega
      rw [agrega h,Finset.card_insert_of_notMem f]
      omega
    by_cases p : (b+1)%6=2
    · obtain ⟨x,a⟩ := (CodexBTechoFisico.paso b).mpr p
      have l := mem.mpr a.1
      have q := Finset.card_pos.mpr (show (lista b).Nonempty from ⟨_,l⟩)
      rw [quita a,Finset.card_erase_of_mem l]
      omega
    rw [queda (by omega) p (by omega)]
    omega

theorem seis (k : ℕ) : (lista (6*k)).card=k := by
  have := saldo (6*k)
  omega

theorem cerrado (p : Admite x) (e : x≤6*k) :
    x ∉ lista (6*k) ↔ ∃ i<k, G (3*i+1)=x := by
  rw [mem,lista_iff p e,not_not]
  constructor
  · rintro ⟨n,h,l,s⟩
    unfold Fila at h
    exact ⟨n/3,by omega,by rwa [show 3*(n/3)+1=n by omega]⟩
  rintro ⟨i,h,t⟩
  exact ⟨_,by unfold Fila;omega,by omega,t⟩

theorem cofinal (x : ℕ) {f : ℕ → ℕ} (q : ∀ a, ∃ i, a≤f i) :
    (∀ i, x≤6*f i → x ∈ lista (6*f i)) ↔ Permanece x := by
  constructor
  · intro h b k
    obtain ⟨i,a⟩ := q b
    exact activo (mem.mp (h i (by omega))) k (by omega)
  exact fun g i a=>mem.mpr (g _ a)

end CodexBSaldo

#print axioms CodexBSaldo.bloque
#print axioms CodexBSaldo.saldo
#print axioms CodexBSaldo.seis
#print axioms CodexBSaldo.cerrado
#print axioms CodexBSaldo.cofinal
