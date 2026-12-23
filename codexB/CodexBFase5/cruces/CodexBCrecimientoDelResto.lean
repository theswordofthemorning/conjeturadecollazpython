import CodexBEstadosDelResto

/- Codex B · Mientras falte un estado, cada peso adicional incorpora
   al menos uno en número. Si la cuenta se estanca, dos elecciones
   de la primera posición fuerzan una traslación por una unidad. -/
namespace CodexBCrecimientoDelResto
open CodexBSumasDeImpares (Forma desplaza prefija unidad)
open CodexBDosOrdenesUnPeso (afin inyeccion tamano fija)
open CodexBEstadosDelResto
open Set
variable {k q r a i x y : ℕ}
set_option maxHeartbeats 1800000

theorem desplaza_primero (a k q r i : ℕ) :
    afin q 1 (3^r*2^i) '' seccion k q r a ⊆ seccion k q (r+1) (a+3^r*2^i) := by
  rintro _ ⟨_,⟨A,t,g,rfl⟩,rfl⟩
  refine ⟨_,prefija t i,g.add_right _,?_⟩
  rw [afin,one_mul,Nat.mod_add_mod]

theorem no_vacio (p : 0<r) (k q : ℕ) : (estados k q r).Nonempty := by
  have f (m : ℕ) : ∃ A, Forma m A := by
    induction m with
    | zero => exact ⟨_,Forma.cero⟩
    | succ m h =>
      obtain ⟨A,t⟩ := h
      exact ⟨_,Forma.paso t 0⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨A,u⟩ := f (m+1)
  obtain ⟨i,_,e⟩ := CodexBColocacionEnDieciocho.coloca (by decide : 1%3≠0) (unidad u) k
  exact ⟨_,_,desplaza u i,e,rfl⟩

theorem suma_unidad (t : 0<r) (v : a%3≠0) (m : ℕ) : (a+3^r*m)%3≠0 := by
  obtain ⟨u,f⟩ := dvd_pow_self 3 t.ne'
  rw [f,mul_assoc, Nat.add_mul_mod_self_left]
  exact v

theorem lleno (l : 0<q) (o : Nat.Coprime 2 q) (t : 0<r)
    (e : (estados k q (r+1)).ncard≤(estados k q r).ncard)
    (v : a%3≠0) :
    afin q 1 (3^r) '' seccion k q r a=seccion k q (r+1) (a+3^r) := by
  have h := desplaza_primero a k q r 0
  rw [pow_zero,mul_one] at h
  have m : (a+3^r)%3≠0 := by simpa using suma_unidad t v 1
  apply Set.eq_of_subset_of_ncard_le h _ (finita l)
  rw [(inyeccion (by simp : Nat.Coprime 1 q) (acota l) (3^r)).ncard_image,
    cuenta l o m,cuenta l o v]
  exact e

theorem camina (l : 0<q) (o : Nat.Coprime 2 q) (t : 0<r)
    (e : (estados k q (r+1)).ncard≤(estados k q r).ncard)
    (v : a%3≠0) (u : x%q∈seccion k q r a) (n : ℕ) :
    (x+3^r*n)%q∈seccion k q r (a+3^r*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    let z := a+3^r*n
    let b := x+3^r*n
    have c : z%3≠0 := suma_unidad t v _
    have g : (b+3^r*2)%q∈seccion k q (r+1) (z+3^r*2) := by
      apply desplaza_primero z k q r 1
      exact ⟨_,ih,by unfold afin;rw [one_mul,Nat.mod_add_mod,pow_one]⟩
    have m : (z+3^r)%3≠0 := by simpa using suma_unidad t c 1
    rw [show z+3^r*2=z+3^r+3^r by omega,←lleno l o t e m] at g
    obtain ⟨y,f,d⟩ := g
    rw [afin,one_mul,show b+3^r*2=b+3^r+3^r by omega] at d
    have p : y ≡ b+3^r [MOD q] := Nat.ModEq.add_right_cancel' (3^r) d
    have h : y=(b+3^r)%q :=
      (Nat.mod_eq_of_lt (show y<q from acota l f)).symm.trans p
    rw [h] at f
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact f

theorem crece (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) (t : 0<r)
    (e : (estados k q (r+1)).ncard≤(estados k q r).ncard) :
    estados k q r=Iio q := by
  obtain ⟨_,A,g,h,rfl⟩ := no_vacio t k q
  apply Set.Subset.antisymm (acota l)
  intro x w
  obtain ⟨i,_,m⟩ := fija l (c.pow_left (r+(k+1))) A x
  rw [pow_add,mul_assoc,add_comm _ A] at m
  have v := camina l o t e (by decide : 1%3≠0)
    (show A%q∈seccion k q r 1 from ⟨_,g,h,rfl⟩) (3^(k+1)*i)
  obtain ⟨B,b,d,f⟩ := v
  have z : 1+3^r*(3^(k+1)*i) ≡ 1 [MOD 3^(k+1)] := by
    rw [mul_left_comm];exact Nat.add_mul_mod_self_left _ _ _
  exact ⟨B,b,d.trans z,f.trans (Eq.trans m (Nat.mod_eq_of_lt w))⟩

theorem cantidad (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) (t : 0<r) (k : ℕ) :
    min q r≤(estados k q r).ncard := by
  change 1≤r at t
  induction r,t using Nat.le_induction with
  | base =>
    have w := (ncard_pos (finita l)).mpr (no_vacio (by decide : 0<1) k q)
    change 0<(estados k q 1).ncard at w
    omega
  | succ r h ih =>
    by_cases v : (estados k q (r+1)).ncard≤(estados k q r).ncard
    · have f := crece l o c h v
      have a := CodexBSumasDeImpares.mas (by positivity : 0<3^(k+1)*q) h
        ((criterio l o c).mpr f)
      rw [(criterio l o c).mp a,tamano];omega
    omega

theorem termina (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (b : q≤r) (k : ℕ) : estados k q r=Iio q :=
  Set.eq_of_subset_of_ncard_le (acota l) (by
    rw [tamano]
    have := cantidad l o c (l.trans_le b) k
    omega) (Set.finite_Iio q)

end CodexBCrecimientoDelResto
#print axioms CodexBCrecimientoDelResto.desplaza_primero
#print axioms CodexBCrecimientoDelResto.no_vacio
#print axioms CodexBCrecimientoDelResto.suma_unidad
#print axioms CodexBCrecimientoDelResto.lleno
#print axioms CodexBCrecimientoDelResto.camina
#print axioms CodexBCrecimientoDelResto.crece
#print axioms CodexBCrecimientoDelResto.cantidad
#print axioms CodexBCrecimientoDelResto.termina
