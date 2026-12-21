import SeparacionPesos

/- Con más exponentes se puede permitir un socio de mayor tamaño.
   Cada exponente lleva exactamente el mismo peso en el promedio. -/
namespace LeyConjunta
open Salidas Reinicios Raices IgualdadIdentitaria CuentaRamas Mayoria
open LeyMayoritaria PesosDistintos Finset
variable {m H J R A N X : ℕ} {s : Finset ℕ}

def techo (m R : ℕ) := Nat.sqrt (18*radio m*R)

def supera (m : ℕ) (s : Finset ℕ) (H J A N : ℕ) : Prop :=
  #s*N < 2*∑ b ∈ s, casos N (fun t => Visita 3 (techo m #s) m b H J (Mayoria.inicio m H J+A+t))

def prueba (m : ℕ) (s : Finset ℕ) : Prop :=
  ∃ H J, 0<J ∧ supera m s H J 0 (3^J)

theorem limites (hm : 3≤m) (hr : 0<R) (h : R+2≤m) :
    4 ≤ techo m R ∧ techo m R < 3*(2*radio m+1) ∧
    techo m R^2 ≤ 18*radio m*R := by
  have hk : 0<radio m := by unfold radio;omega
  have d : R≤2*radio m := by unfold radio;omega
  have z : techo m R^2 ≤ 18*radio m*R := Nat.sqrt_le' _
  refine ⟨Nat.le_sqrt.mpr ?_,?_,z⟩
  · have u := Nat.mul_le_mul hk hr
    nlinarith only [u]
  · by_contra! g
    have u := Nat.pow_le_pow_left g 2
    have k := Nat.mul_le_mul_left (18*radio m) d
    nlinarith only [u,k,z,hk]

theorem impide (hm : Minimo m) (hr : 0 < #s) (h : #s+2≤m)
    (he : Separados m s) (hs : ∀ b∈s, 0<b) (hn : 3^J ∣ N) :
    ¬ supera m s H J A N := by
  intro z
  have k : 0<radio m := by unfold radio;omega
  have pi : Piso m H J (radio m) := by
    intro i _ _ L _ r b e
    have d := hm.2 _ b (QuinceMenos.encuentro e.symm)
    unfold radio;omega
  have t : 3≤m := by omega
  obtain ⟨_,hq,hc⟩ := limites t hr h
  have f := conjunto pi hq he hs (Nat.le_add_right _ A) hn
  have g := Nat.mul_le_mul_right N hc
  unfold supera Mayoria.inicio at z
  have d := Nat.mul_lt_mul_of_pos_left z k
  linarith only [f,g,d]

theorem llena (hm : 3≤m) (hr : 0 < #s) (h : #s+2≤m) (hs : ∀ b∈s, 0<b)
    (hx : LlegaA1 m) : prueba m s := by
  obtain ⟨i,e⟩ := hx
  obtain ⟨k,a|a⟩ := ColaCeros.abreviado i m
  · obtain ⟨j,hj⟩ := dos (show 1<m by omega) ⟨k,a.trans e⟩
    have hq := (limites hm hr h).1
    have f (b : ℕ) (hb : b∈s) (t : ℕ) :
        Visita 3 (techo m #s) m b j 1 (Mayoria.inicio m j 1 + 0 + t) := by
      obtain ⟨l,d,u,D,c,g,M,r,p,w,z⟩ :=
        total (show 1<m by omega) hj (Nat.le_refl _) (hs _ hb)
          (show 0<1 by decide) (Mayoria.inicio m j 1 + 0 + t)
      exact ⟨l,d,u,D,c,g,M,r,p,w,z.trans_le (Nat.mul_le_mul_right _ hq)⟩
    refine ⟨j,1,by decide,?_⟩
    unfold supera
    have u : (∑ b ∈ s, casos (3^1) (fun t =>
        Visita 3 (techo m #s) m b j 1 (Mayoria.inicio m j 1+0+t))) =
        ∑ _b ∈ s, (3^1 : ℕ) := by
      apply sum_congr rfl
      intro b hb
      simp only [casos,CuentaRamas.lista,f b hb]
      simp
    rw [u,sum_const,smul_eq_mul]
    omega
  · omega

def bloque (R : ℕ) := Icc 1 R

theorem criterio (p : 0<R) (w : R+2≤X)
    (hh : ∀ m, Minimo m → 1<m → X≤m ∧ Distancia m R) :
    Collatz ↔ ∀ m, X≤m → m%MF ∈ QuinceMenos.pendientes → prueba m (bloque R) := by
  have c : #(bloque R)=R := by simp [bloque,Nat.card_Icc]
  have a : 0 < #(bloque R) := by omega
  have b : ∀ d∈bloque R, 0<d := by
    intro d hd
    exact (mem_Icc.mp hd).1
  constructor
  · intro h m z _
    exact llena (by omega) a (by omega) b (h _ (by omega))
  · intro z x hx
    obtain ⟨m,hm,e,_⟩ := Raices.existe hx
    have d : m=1 := by
      by_contra! g
      have j := hm.1
      have m2 : 1<m := by omega
      obtain ⟨v,l⟩ := hh m hm m2
      obtain ⟨H,J,_,f⟩ := z _ v (obligado hm m2).2
      have dif : Separados m (bloque R) := by
        apply no_comparte l
        intro i hi j hj
        have := (mem_Icc.mp hi).1
        have := (mem_Icc.mp hj).2
        omega
      exact impide hm a (by omega) dif b dvd_rfl f
    exact (llega_a_1_iff x).mpr (by rwa [d] at e)

theorem corta :
    Collatz ↔ ∀ m, 589824≤m → m%MF ∈ QuinceMenos.pendientes →
      prueba m (bloque 2301) := by
  exact criterio (by decide) (by decide)
    (fun _ hm h => ⟨(obligado hm h).1,SeparacionPesos.corto hm h⟩)

theorem larga (hc : DescensosPadres.cubre) :
    Collatz ↔ ∀ m, 1236950581248≤m → m%MF ∈ QuinceMenos.pendientes →
      prueba m (bloque 10781274) := by
  exact criterio (by decide) (by decide)
    (fun _ hm h => ⟨SeparacionPesos.piso_panel hm h hc,SeparacionPesos.largo hm h hc⟩)

end LeyConjunta
#print axioms LeyConjunta.impide
#print axioms LeyConjunta.criterio
#print axioms LeyConjunta.corta
#print axioms LeyConjunta.larga
