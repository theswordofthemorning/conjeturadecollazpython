import CodexBRecortarLosTritos

/- Codex B · Si una fecha da todos los destinos, también lo hacen
   todas las posteriores. Si sirve un peso, el siguiente cuesta a
   lo sumo cuatro fechas adicionales. -/
namespace CodexBMonotoniaDeRelojes
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBPesoNecesario (Pleno Estable)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B)
attribute [local irreducible] Salidas.T iterar peso
variable {q d h M N K z j r : ℕ}
set_option maxHeartbeats 1400000

theorem cuatro (p : z%3≠0) : ∃ y, y%3≠0 ∧ iterar 4 y=z ∧ peso 4 y=1 := by
  have v : ∃ i<4, ∃ y, y%3≠0 ∧ 3*y+2^i=2^4*z := by
    by_cases t : z%3=1
    · by_cases e : z%9=4
      · exact ⟨2,by decide,(16*z-4)/3,by omega,by omega⟩
      exact ⟨0,by decide,(16*z-1)/3,by omega,by omega⟩
    by_cases e : z%9=8
    · exact ⟨3,by decide,(16*z-8)/3,by omega,by omega⟩
    exact ⟨1,by decide,(16*z-2)/3,by omega,by omega⟩
  obtain ⟨i,t,y,g,f⟩ := v
  exact ⟨y,g,CodexBUnImparEnFechaFija.recorre f t⟩

theorem acumula (g : Pleno M K N) (p : 0<K+r)
    (u : ∀ z, z%3≠0 → ∃ y, y%3≠0 ∧ iterar j y=z ∧ peso j y=r) :
    Pleno M (K+r) (N+j) := by
  intro a l
  ext z
  constructor
  · rintro ⟨x,t,_,f,rfl⟩
    exact CodexBTodosLosResiduos.necesario t (by rwa [f])
  intro e
  obtain ⟨y,t,v,w⟩ := u z e
  have h : y∈imagen a M N K := by rw [g a l];exact t
  obtain ⟨x,m,b,d,c⟩ := h
  exact ⟨x,m,b,by rw [Cota.sumaPeso,c,d,w],by rw [sumar,c,v]⟩

theorem tarde (g : Pleno M K N) (p : 0<K) (j : ℕ) : Pleno M K (N+j) := by
  apply acumula (r:=0) g p
  intro z t
  exact ⟨2^j*z,CodexBPasoTernario.unidad z t j,CodexBCopiasEnProgresion.quita z j,
    CodexBUnImparEnFechaFija.ceros z j⟩

theorem siguiente (g : Pleno M K N) : Pleno M (K+1) (N+4) :=
  acumula g (by omega) (fun _ e=>cuatro e)

theorem una (p : 0<K) : Estable M K ↔ ∃ N, Pleno M K N := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,h _ le_rfl⟩
  rintro ⟨N,t⟩
  refine ⟨N,fun n h=>?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact tarde t p j

theorem persiste (g : Estable M K) (p : K≤r) : Estable M r := by
  induction r,p using Nat.le_induction with
  | base => exact g
  | succ r _ ih =>
    obtain ⟨N,t⟩ := ih
    exact (una (by omega)).mpr ⟨_,siguiente (t _ le_rfl)⟩

theorem umbral (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) (d h : ℕ) :
    ∃ K₀, d<K₀ ∧ K₀≤d+q ∧ ∀ K, 0<K →
      ((∃ N, Pleno (B d h q) K N) ↔ K₀≤K) := by
  classical
  have u : ∃ k, 0<k ∧ Estable (B d h q) k :=
    ⟨d+q,by omega,CodexBTablaDelResto.basta l o c le_rfl h⟩
  obtain ⟨p,e⟩ := Nat.find_spec u
  refine ⟨Nat.find u,((CodexBTablaDelResto.exacta l o c p).mp e).1,
    Nat.find_min' u ⟨by omega,CodexBTablaDelResto.basta l o c le_rfl h⟩,?_⟩
  intro K t
  rw [←una t]
  exact ⟨fun v=>Nat.find_min' u ⟨t,v⟩,persiste e⟩

end CodexBMonotoniaDeRelojes
#print axioms CodexBMonotoniaDeRelojes.cuatro
#print axioms CodexBMonotoniaDeRelojes.acumula
#print axioms CodexBMonotoniaDeRelojes.tarde
#print axioms CodexBMonotoniaDeRelojes.siguiente
#print axioms CodexBMonotoniaDeRelojes.una
#print axioms CodexBMonotoniaDeRelojes.persiste
#print axioms CodexBMonotoniaDeRelojes.umbral
