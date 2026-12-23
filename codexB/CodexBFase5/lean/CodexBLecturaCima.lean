import CodexBRamasPrecio
import CodexBRectaFisica

/- Codex B · Para leer L* basta decidir quién se retira en
   p+D t con cualquier D fijo y todos los t positivos. -/
namespace CodexBLecturaCima
open Salidas Reinicios CodexBPrimerExceso CodexBRamasPrecio CodexBUmbralArbol
open CodexBCima CodexBRecorrido CodexBTechoFisico CodexBFila CodexBLimiteL
variable {b K t i x y u v : ℕ}

def Lee (b y : ℕ) :=
  ∃ D E, 0<D ∧ ∀ t, 0<t → SaleDeLista (b+D*t) (y+E*t)

theorem limite_de_lee (p : Admite x) (r : cima x=b+1) (h : Lee b y) :
    limite x=y := by
  obtain ⟨D,E,a,h⟩ := h
  obtain ⟨s,d,z,f,_,m⟩ := CodexBCimaAfin.cima_afin x
  have j := f.pos
  have k := z.pos
  apply CodexBRectaFisica.intercepto (ley p) (u:=s*(D*6)) (v:=E*(d*6)) (by positivity)
  intro t l
  have q : Admite (x+s*(D*6)*t) :=
    (CodexBEntornoZona.admite6 _ _ (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_left 6 D) _) _)).mpr p
  have g : cima (x+s*(D*6)*t)=b+D*(d*6*t)+1 := by
    rw [mul_assoc s,m _ (by positivity),r]
    ring
  rw [mul_assoc E]
  exact unico_por_altura (retiro q g) (h _ (by positivity))

def Izquierda (b i x : ℕ) := Cabeza b 0 (b+1) i x

theorem raiz (g : Grande b K t) : Corte b K t 0 (b+1) (b+3^K*t) :=
  ⟨g,⟨by omega,rfl,Or.inl rfl⟩,by rw [F0];omega⟩

theorem existe (h : (b+1)%6=2) : ∃ i x, Izquierda b i x := by
  let K := b+1
  let t := 6*(b+1)
  have a : Grande b K t := ⟨by unfold K;omega,by unfold t;omega⟩
  let B := b+3^K*t
  let z := (2*(B+1)-1)/3
  have w : (B+1)%6=2 := by unfold B t;rw [mul_left_comm];omega
  have l : z≤B := by unfold z;omega
  have e : T z=B+1 := by unfold z T;split <;> omega
  exact (raiz a).existe (u:=z) (by unfold z;omega) l
    (Sale.dentro l (by rw [e];exact .fuera (by omega : B<B+1)))

theorem corta (a : Lider b (b+1) x) (v : 0<u) (m : u<x)
    (e : iterar i (b+1)=u) (r : ∀ k< i, iterar k (b+1)≤b+1) :
    SaleDeLista b x := by
  refine ⟨⟨_,a⟩,?_⟩
  rintro ⟨s,_,_,h,w⟩
  have f : Sale (b+1) (b+1) s := despues a.2.2.1 (by omega) h
  obtain ⟨j,g,t⟩ := hasta f
  have l : i≤j := by
    by_contra! q
    have := r j q
    rw [g] at this
    exact (mayor f).not_ge this
  obtain ⟨k,y⟩ := Nat.exists_eq_add_of_le l
  rw [y,sumar,e] at g
  exact w _ v m (desde (i:=k) (fun d z=>by rw [←e,←sumar];exact t _ (by omega))
    (by rw [g];exact Sale.fuera (mayor f)))

theorem fusion (a : Lider b (b+1) x) (d : Lider b v y)
    (u : b+1<v) (q : Sale (b+1) (b+1) v) :
    SaleDeLista b (if y<x then x else y) := by
  have r := prolonga a.2.2.1 (by omega : b≤b+1) q
  have h := CodexBTechoFisico.sigue d.2.2.1 u
  split
  · rename_i m
    refine ⟨⟨_,a⟩,?_⟩
    rintro ⟨w,_,_,e,l⟩
    have := unico r e
    subst w
    exact l y d.1 m h
  rename_i m
  have c : x<y := by
    by_contra! g
    have eq : y=x := by omega
    rw [eq] at d
    have := unico a.2.2.1 d.2.2.1
    omega
  refine ⟨⟨_,d⟩,?_⟩
  rintro ⟨w,_,_,e,l⟩
  have := unico h e
  subst w
  exact l x a.1 c r

end CodexBLecturaCima

#print axioms CodexBLecturaCima.limite_de_lee
#print axioms CodexBLecturaCima.existe
#print axioms CodexBLecturaCima.corta
#print axioms CodexBLecturaCima.fusion
