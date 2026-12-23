import CodexBMarcasComunes

/- Codex B · Por lejos que se avance en cualquiera de los dos recorridos
   de una misma clase, se vuelve a encontrar un nombre común. -/
namespace CodexBMismoNombre
open Filter Salidas CodexBCima CodexBEntrada CodexBRecorrido CodexBFila
open CodexBLimiteL CodexBPermanentePrecio CodexBMarcasComunes CodexBDicotomia
open CodexBPredecesores IgualdadIdentitaria
variable {x y z m v : ℕ}

theorem umbral (F : ℕ → ℕ) (N : ℕ) : ∃ B, ∀ n≤N, F n≤B := by
  induction N with
  | zero => exact ⟨F 0,fun n h=>by rw [show n=0 by omega]⟩
  | succ k ih =>
    obtain ⟨a,g⟩ := ih
    refine ⟨a+F (k+1),?_⟩
    intro n h
    rcases h.eq_or_lt with r|r
    · rw [r];omega
    have := g n (by omega)
    omega

theorem despues (g : Raices.Minimo m) (h : Permanente v) (e : Identicos m v)
    (N : ℕ) : ∃ y i j, N<y ∧ N < i ∧ N<j ∧ Admite y ∧
      L^[i] m=y ∧ limite^[j] v=y := by
  obtain ⟨a,f⟩ := umbral (fun i=>cima (L^[i] m)) N
  obtain ⟨b,k⟩ := umbral (fun j=>cima (limite^[j] v)) N
  obtain ⟨c,o⟩ := umbral cima N
  obtain ⟨y,t,u,⟨i,d⟩,j,w⟩ := altas g h e (a+b+c)
  refine ⟨y,i,j,?_,?_,?_,u,d,w⟩
  · exact lt_of_not_ge (fun l=>(show c<cima y by omega).not_ge (o y l))
  · by_contra! l
    have z : cima (L^[i] m)≤a := f i l
    rw [d] at z
    omega
  · by_contra! l
    have z : cima (limite^[j] v)≤b := k j l
    rw [w] at z
    omega

theorem encuentro (p : Admite x) (q : Admite z) (s : ¬Vuelve x)
    (r : Diverge z) (h : Identicos x z) (N : ℕ) :
    ∃ y i j, N<y ∧ N < i ∧ N<j ∧ Admite y ∧ L^[i] x=y ∧ limite^[j] z=y := by
  obtain ⟨m,u,k,f⟩ := CodexBRayo.arranque p s
  obtain ⟨v,g,l,t⟩ := CodexBRayoPrecio.arranque q ((largo q).mp r)
  have a := CodexBPermanencia.minimo u
  have b := (pasos (CodexBEntrada.cumple a) k).2
  have c := (conserva (admite g) l).2
  rw [f] at b
  rw [t] at c
  obtain ⟨y,i,j,d,i',j',w,e,z'⟩ := despues a g
    (identicos_trans (identicos_trans b h) (identicos_symm c)) (N+k+l)
  refine ⟨y,i-k,j-l,by omega,by omega,by omega,w,?_,?_⟩
  · rw [←f,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega),e]
  · rw [←t,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega),z']

theorem mismo (p : Admite x) (s : ¬Vuelve x) (r : Diverge x) (N : ℕ) :
    ∃ y i j, N<y ∧ N < i ∧ N<j ∧ Admite y ∧ L^[i] x=y ∧ limite^[j] x=y ∧
      ¬Vuelve y ∧ Diverge y := by
  obtain ⟨y,i,j,l,u,v,g,a,b⟩ := encuentro p p s r (identicos_refl _) N
  have n : ¬Vuelve y := by rw [←a,CodexBRayo.viaja];exact s
  have h : ¬Regresa y := by rw [←b,CodexBRayoPrecio.por_orbita];exact (largo p).mp r
  exact ⟨y,i,j,l,u,v,g,a,b,n,(largo g).mpr h⟩

theorem arbitrario (p : 0<x) (s : ¬Repite x) (N : ℕ) :
    ∃ y, N<y ∧ Admite y ∧ Identicos x y ∧ ¬Vuelve y ∧ Diverge y := by
  obtain ⟨m,v,a,g,b,h,_⟩ := misma_clase p s
  have q := CodexBEntrada.cumple g
  have u := admite h
  have t := identicos_trans (identicos_symm a) b
  obtain ⟨y,i,j,l,_,_,r,w,k⟩ := despues g h t N
  have f : ¬Repite m := fun c=>s ((CodexBEntrada.clase a).mpr c)
  have e := CodexBRayo.primero (CodexBPermanencia.persiste g (CodexBEntrada.fuga.mp f))
  have o := identicos_trans a (pasos q i).2
  rw [w] at o
  exact ⟨y,l,r,o,by rw [←w,CodexBRayo.viaja];exact e,(largo r).mpr (by
    rw [←k,CodexBRayoPrecio.por_orbita];exact CodexBRayoPrecio.primero h)⟩

theorem criterio : (∃ x, 0<x ∧ ¬Repite x) ↔ ∃ y, Admite y ∧ ¬Vuelve y ∧ Diverge y := by
  constructor
  · rintro ⟨x,p,s⟩
    obtain ⟨y,_,a,_,u,r⟩ := arbitrario p s 0
    exact ⟨y,a,u,r⟩
  rintro ⟨y,a,_,r⟩
  exact CodexBDicotomia.fuga.mpr ⟨y,a,r⟩

end CodexBMismoNombre

#print axioms CodexBMismoNombre.encuentro
#print axioms CodexBMismoNombre.mismo
#print axioms CodexBMismoNombre.arbitrario
#print axioms CodexBMismoNombre.criterio
