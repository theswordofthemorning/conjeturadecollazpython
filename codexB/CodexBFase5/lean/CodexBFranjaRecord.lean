import CodexBRecordCercano

/- Codex B · Un testigo por cada escala suficientemente grande de
   una fuga. La marca impar se prolonga hasta la primera cima par. -/
namespace CodexBFranjaRecord
open Salidas Reinicios CodexBRecordPrecio CodexBRecordCercano CodexBPrecioOrbita
open CodexBPrimerRecord CodexBCima CodexBFranja CodexBEntrada
variable {x y i j N k : ℕ}

theorem escala (p : 0<x) (h : ¬Repite x) :
    ∃ N₀, ∀ N≥N₀, ∃ j, Record x j ∧ N < iterar j x ∧ iterar j x+1<2*N := by
  classical
  have t := fuga.mp h
  obtain ⟨a,f⟩ := cola p t
  let y := iterar a x
  have q : 0<y := BasesPadres.positivo _ _ p
  have w : Function.Injective (fun i=>iterar i y) := by
    intro i j e
    change iterar i (iterar a x)=iterar j (iterar a x) at e
    rw [←sumar,←sumar] at e
    have l : a+i=a+j := t e
    omega
  refine ⟨16*y+2^a*y,?_⟩
  intro N l
  let C := N/y+1
  have m : 2^a≤C := (Nat.le_div_iff_mul_le q).mpr (by omega : 2^a*y≤N) |>.trans
    (Nat.le_succ _)
  obtain ⟨n,u⟩ := sube q w C
  have r : ∃ i, 2^i*C<3^peso i y := ⟨n,u n le_rfl⟩
  let d := Nat.find r
  have e : Primero y C d := ⟨Nat.find_spec r,fun _ v=>le_of_not_gt (Nat.find_min r v)⟩
  have g := Nat.div_add_mod N y
  have b := Nat.mod_lt N q
  have s : N<C*y ∧ C*y≤N+y := by
    unfold C
    rw [Nat.succ_mul,mul_comm (N/y)]
    omega
  have v := cerca q f e s.1 s.2 (by omega)
  exact ⟨a+d,agrega e m,by rw [sumar];exact v⟩

theorem par (p : 0<x) (r : Cima x j) : iterar j x%6=2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.1.1.ne'
  have h := supera p (by omega : i≤ i+1) (r.1.2 i (by omega))
  have u := r.2
  rw [CodexBVisita.paso] at h u ⊢
  unfold T at h u ⊢
  split_ifs at * <;> omega

theorem marcas (p : 0<x) (h : ¬Repite x) :
    ∃ a, ∀ k≥a, ∃ j, Cima x j ∧ Franja k (iterar j x) := by
  obtain ⟨a,u⟩ := escala p h
  refine ⟨a,?_⟩
  intro k l
  obtain ⟨j,r,m,e⟩ := u (2^k) (l.trans (Nat.lt_two_pow_self.le))
  obtain ⟨s,v⟩ := correcta (iterar j x)
  obtain ⟨i,_,w,b⟩ := extiende s r rfl
  have g : Cima x i := ⟨w,by rw [b];exact v⟩
  refine ⟨i,g,?_,?_,par p g⟩
  · rw [b];exact m.le.trans (orden s)
  rw [b]
  exact CodexBFranja.tope s (by rw [pow_succ'];exact e)

end CodexBFranjaRecord

#print axioms CodexBFranjaRecord.escala
#print axioms CodexBFranjaRecord.marcas
