import LeyMayoritaria

/- El coste de cada r se carga a una sola de las potencias de tres.
   El conjunto de exponentes puede ser cualquier conjunto finito.
   Los topes H,J, el inicio y el ancho se fijan de antemano. -/
namespace PesosDistintos
open Salidas Reinicios Cota CitasProporcionales Finset CuentaRamas Mayoria
open scoped Classical
variable {P Q B H J K m r N A u L h i : ℕ} {s : Finset ℕ}

def Separados (m : ℕ) (s : Finset ℕ) : Prop :=
  ∀ b∈s, ∀ c∈s, ∀ h L i j r, Alineados m b h r L → Alineados m c i r j → b=c

theorem separa (he : Function.Injective fun i => iterar i m) (s : Finset ℕ) :
    Separados m s := fun _ _ _ _ _ _ _ _ _ p q => peso_unico he p q

theorem sola (P Q H J K N A : ℕ) (he : Separados m s) (hn : 3^J ∣ N) :
    4*P^2*K*(K+1)*
      (∑ b ∈ s, casos N (fun t => Marca P Q m b H J (2*K+1) (A+t))) ≤ Q^2*N := by
  by_cases z : ∃ b∈s, ∃ h L, Alineados m b h (2*K+1) L
  · obtain ⟨b,hb,h,L,p⟩ := z
    rw [sum_eq_single_of_mem b hb]
    · exact una P Q m b H J A K N hn
    intro c hc ne
    apply ninguna
    rintro t _ ⟨i,_,j,q,_⟩
    exact ne (he c hc b hb i j h L _ q p)
  · rw [sum_eq_zero]
    · simp
    intro b hb
    apply ninguna
    rintro t _ ⟨h,_,L,p,_⟩
    exact z ⟨b,hb,h,L,p⟩

theorem banda (P Q H J N A n : ℕ) (he : Separados m s) (hn : 3^J ∣ N) :
    4*P^2*K*(∑ b ∈ s, casos N (fun t => Franja P Q m b H J K n (A+t))) ≤ Q^2*N := by
  induction n generalizing K with
  | zero =>
    rw [sum_eq_zero]
    · simp
    intro b _
    apply ninguna
    rintro t _ ⟨u,_,_,_⟩
    omega
  | succ n ih =>
    have e :
        (∑ b ∈ s, casos N (fun t => Franja P Q m b H J K (n+1) (A+t))) ≤
        (∑ b ∈ s, casos N (fun t => Marca P Q m b H J (2*K+1) (A+t))) +
        (∑ b ∈ s, casos N (fun t => Franja P Q m b H J (K+1) n (A+t))) := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro b _
      apply CuentaRamas.union
      rintro t _ ⟨u,a,c,d⟩
      by_cases f : u=K
      · exact f ▸ Or.inl d
      · exact Or.inr ⟨u,by omega,by omega,d⟩
    have a := sola P Q H J K N A he hn
    have d := Nat.mul_le_mul_left K (ih (K:=K+1))
    have z := Nat.mul_le_mul_left (4*P^2*K*(K+1)) e
    apply Nat.le_of_mul_le_mul_left _ (show 0<K+1 by omega)
    linarith only [a,d,z]

theorem conjunto (hp : Piso m H J K) (hk : Q<P*(2*K+1))
    (he : Separados m s) (hs : ∀ b∈s, 0<b)
    (ha : Inicio P m H J ≤ A) (hn : 3^J ∣ N) :
    4*P^2*K*(∑ b ∈ s, casos N (fun t => Visita P Q m b H J (A+t))) ≤ Q^2*N := by
  refine le_trans ?_ (banda P Q H J N A (Q*3^J+1) (K:=K) he hn)
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro b hb
  apply incluir
  intro t _ v
  obtain ⟨u,a,c,e⟩ := marca hp hk (hs b hb) (ha.trans (Nat.le_add_right A t)) v
  exact ⟨u,a,by omega,e⟩


/- Si dos exponentes distintos comparten centro, el mayor menos el menor
   cuenta exactamente los pasos impares de una vuelta positiva. -/
theorem vuelta {b c : ℕ} (p : Alineados m b h r L) (q : Alineados m c i r J)
    (bc : b<c) :
    ∃ n, 0<n ∧ iterar n (iterar (h+i) m)=iterar (h+i) m ∧
      peso n (iterar (h+i) m)=c-b := by
  obtain ⟨e,u⟩ := p
  obtain ⟨f,v⟩ := q
  have x : iterar (L+i) r=iterar (h+i) m := by
    rw [Salidas.sumar,e,←Salidas.sumar]
  have y : iterar (J+h) r=iterar (h+i) m := by
    rw [Salidas.sumar,f,←Salidas.sumar,add_comm i]
  have z : peso (J+h) r+b = peso (L+i) r+c := by
    have d := sumaPeso h i m
    have g := sumaPeso i h m
    rw [add_comm i] at g
    rw [sumaPeso,sumaPeso,e,f]
    omega
  have lt : L+i < J+h := by
    by_contra! w
    obtain ⟨a,t⟩ := Nat.exists_eq_add_of_le w
    rw [t,sumaPeso (J+h) a] at z
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lt.le
  rw [hn,sumaPeso,x] at z
  rw [hn,Salidas.sumar,x] at y
  exact ⟨n,by omega,y,by omega⟩

def Distancia (m R : ℕ) : Prop :=
  ∀ h n, 0<n → iterar n (iterar h m)=iterar h m → R≤peso n (iterar h m)

theorem no_comparte {R : ℕ} (hr : Distancia m R) (hs : ∀ b∈s, ∀ c∈s, c-b<R) :
    Separados m s := by
  intro b hb c hc h l i j r p q
  rcases lt_trichotomy b c with a|a|a
  · obtain ⟨n,hn,e,w⟩ := vuelta p q a
    have d := hr _ _ hn e
    rw [w] at d
    exact False.elim ((hs _ hb _ hc).not_ge d)
  · exact a
  · obtain ⟨n,hn,e,w⟩ := vuelta q p a
    have d := hr _ _ hn e
    rw [w] at d
    exact False.elim ((hs _ hc _ hb).not_ge d)

end PesosDistintos
#print axioms PesosDistintos.conjunto
#print axioms PesosDistintos.no_comparte
#print axioms PesosDistintos.separa
