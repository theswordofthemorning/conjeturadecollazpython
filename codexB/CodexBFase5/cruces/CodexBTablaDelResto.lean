import CodexBCrecimientoDelResto

/- Codex B · Regla finita exacta de transición. A partir de la
   primera capa, cada estado t se transporta mediante aplicaciones
   afines que conservan la normalización ternaria. -/
namespace CodexBTablaDelResto
open CodexBSumasDeImpares (Forma unidad desplaza)
open CodexBEstadosDelResto (estados seccion acota recobra criterio)
open CodexBOrdenarImpares (vuelta)
open CodexBVentanaTernaria (largo potencia)
open CodexBSemillaDeProgresion (B C)
open CodexBPesoNecesario (Estable)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {k q r a b x j d h K : ℕ}
set_option maxHeartbeats 1800000

def E (k q : ℕ) := (3^(k+1)*q).totient

theorem reduce (o : Nat.Coprime 2 q) (k i : ℕ) :
    2^(i%E k q) ≡ 2^i [MOD 3^(k+1)] ∧ 2^(i%E k q) ≡ 2^i [MOD q] := by
  have g := vuelta (((by decide : Nat.Coprime 2 3).pow_right (k+1)).mul_right o) i
  exact ⟨g.of_dvd (dvd_mul_right _ _),g.of_dvd (dvd_mul_left _ _)⟩

theorem primero (l : 0<q) (o : Nat.Coprime 2 q) :
    x∈estados k q 1 ↔ ∃ i<E k q, 2^i ≡ 1 [MOD 3^(k+1)] ∧ 2^i%q=x := by
  constructor
  · rintro ⟨_,f,u,rfl⟩
    cases f with
    | paso g j =>
      cases g
      simp only [mul_zero,zero_add] at *
      obtain ⟨b,c⟩ := reduce o k j
      exact ⟨_,Nat.mod_lt j (by unfold E;apply Nat.totient_pos.mpr;positivity),b.trans u,c⟩
  rintro ⟨i,_,t,e⟩
  exact ⟨_,Forma.paso Forma.cero i,by simpa using t,by simpa using e⟩

theorem avanza (l : 0<q) (o : Nat.Coprime 2 q) (t : 0<r) :
    x∈estados k q (r+1) ↔ ∃ y∈estados k q r, ∃ j<largo k, ∃ i<E k q,
      3*2^j+2^i ≡ 1 [MOD 3^(k+1)] ∧ (3*2^j*y+2^i)%q=x := by
  constructor
  · rintro ⟨_,v,b,rfl⟩
    cases v with
    | @paso _ A f i =>
      have u : A%3≠0 := by
        cases r with
        | zero => omega
        | succ _ => exact unidad f
      obtain ⟨j,g,e⟩ := potencia u k
      have w : A%q∈seccion k q r A := ⟨A,f,Nat.ModEq.rfl,rfl⟩
      rw [←recobra l o u _ _ _ e] at w
      obtain ⟨y,h,a⟩ := w
      rw [CodexBDosOrdenesUnPeso.afin,add_zero] at a
      obtain ⟨d,m⟩ := reduce o k i
      refine ⟨y,h,j,g,_,Nat.mod_lt i (by unfold E;apply Nat.totient_pos.mpr;positivity),
        ((e.mul_left 3).add d).trans b,?_⟩
      rw [mul_assoc]
      exact ((show 2^j*y ≡ A [MOD q] from a).mul_left 3).add m
  rintro ⟨_,⟨A,f,t,rfl⟩,j,_,i,_,g,rfl⟩
  refine ⟨_,Forma.paso (desplaza f j) i,?_,?_⟩
  · apply Nat.ModEq.trans _ g
    have v := t.mul_left (2^j)
    rw [mul_one] at v
    exact (v.mul_left 3).add_right _
  rw [mul_assoc]
  exact (((Nat.mod_modEq A q).symm.mul_left (2^j)).mul_left 3).add_right _

theorem exacta (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) (p : 0<K) :
    Estable (B d h q) K ↔ d<K ∧ estados (K+h-1) q (K-d)=Set.Iio q := by
  rw [CodexBSuficienciaDeLasSumas.criterio l o p,←criterio l o c,
    Nat.sub_add_cancel (by omega : 1≤K+h),C]

theorem basta (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (t : d+q≤K) (h : ℕ) : Estable (B d h q) K :=
  (exacta l o c (by omega)).mpr
    ⟨by omega,CodexBCrecimientoDelResto.termina l o c (by omega) _⟩

end CodexBTablaDelResto
#print axioms CodexBTablaDelResto.reduce
#print axioms CodexBTablaDelResto.primero
#print axioms CodexBTablaDelResto.avanza
#print axioms CodexBTablaDelResto.exacta
#print axioms CodexBTablaDelResto.basta
