import CodexBBarreraEmparejar

/- Codex B · La barrera sobrevive aunque se emparejen los 2^373
   índices a voluntad, uno a uno, se añada el mismo multiplicador
   impar al paso y se escojan tiempos libres acotados en cada pareja. -/
namespace CodexBCorte373
open CodexBBarreraEmparejar CodexBRepartoBinomial CodexBFormaReducida
open CodexBReduccionClasica CodexBPendientesImpares Reinicios Finset
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {d a m x y : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

def Pareja (x y d a s t : ℕ) :=
  Clasica (x+589824*s) (589824*2^d*a) (y+589824*t) (589824*2^d*a)

theorem costo (p : Odd a) (r : S ⊆ range (2^d))
    (t : ∀ s∈S, f s<2^d) (u : Set.InjOn f ↑S) (w : peso 16 y=peso 16 x+m)
    (e : ∀ s∈S, Pareja x y d a s (f s)) (l : ℕ) :
    S.card+banda d l m≤2^d := by
  apply padres r t u w _ l
  intro s h
  have v := e s h
  have q : Odd (9*a) := (by decide : Odd (9:ℕ)).mul p
  rw [Pareja,show (589824:ℕ)*2^d*a=2^(16+d)*(9*a) by rw [pow_add];ring,
    clasica q q,←exacta q q,mismo_paso q] at v
  exact v.2

theorem extremos : 91∈QuinceMenos.pendientes ∧ 65535∈QuinceMenos.pendientes ∧
    peso 16 91=11 ∧ peso 16 65535=16 := by decide +kernel

theorem banda5 : 2039711314*2^373<10000000000*banda 373 184 5 ∧
    10000000000*banda 373 184 5<2039711315*2^373 := by
  simp only [banda,Nat.choose_eq_fast_choose]
  decide +kernel

theorem banda16 : 5925502396*2^373<10000000000*banda 373 179 16 ∧
    10000000000*banda 373 179 16<5925502397*2^373 := by
  simp only [banda,Nat.choose_eq_fast_choose]
  decide +kernel

theorem techo (p : Odd a) (r : S ⊆ range (2^373))
    (t : ∀ s∈S, f s<2^373) (u : Set.InjOn f ↑S)
    (e : ∀ s∈S, Pareja 91 65535 373 a s (f s)) :
    10000000000*S.card<7960288686*2^373 := by
  have g := costo (m:=5) p r t u (by rw [extremos.2.2.1,extremos.2.2.2]) e 184
  have v := banda5.1
  omega

theorem techo_fila : 10000000000*(CodexBCuentaBloques.bien 9 16 373).card<
    4074497604*2^373 := by
  open Classical in
    have r : CodexBCuentaBloques.bien 9 16 373 ⊆ range (2^373) :=
      filter_subset _ _
    have h : ∀ s∈CodexBCuentaBloques.bien 9 16 373,
        peso (16+373) (0+589824*s)=peso (16+373) (65535+589824*id s) := by
      intro s l
      have a := (mem_filter.mp l).2 65535 (by decide)
      rw [zero_add,id_eq,add_comm 65535]
      exact a.2.symm
    have g := padres (x:=0) (y:=65535) (f:=id) (m:=16) r (fun i e=>mem_range.mp (r e))
      (Set.injOn_id _) (by decide +kernel) h 179
    have v := banda16.1
    omega

end CodexBCorte373
#print axioms CodexBCorte373.costo
#print axioms CodexBCorte373.extremos
#print axioms CodexBCorte373.banda5
#print axioms CodexBCorte373.banda16
#print axioms CodexBCorte373.techo
#print axioms CodexBCorte373.techo_fila
