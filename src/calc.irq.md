#(metadata
    #:title "关于演算")

irinquia的演算是很简单的按值调用ANF, 加上必要的模态, 区域, 以及协议系统. 不过演算的目的只是数学合法性, 而具体实现需要讲究效率, 所以同一样东西在演算里的定义/lowering和实现里的样子完全没有关系, 可能一样, 也可能不一样.

这只是个说明性文档, 所以很多平凡的东西就不展示了: 任何一个受过训练的读者都应该能平凡地补全它们~~, 而未受训练的读者写出来了也得先训练才能读懂~~.

这套演算本身很大程度上是为了native世界服务的: image世界里动态类型是祖宗之法#{footnote ~~天命不足畏, 祖宗不足法, 人言不足恤~~}, 所以要做演算会更复杂一点, 很多确定性的东西也只能动态做, 或者推给gc之类的设施做.

#(define (elam x e) {#lambda #x.#thin#e})
#(define (elet x e1 e2) {#{kw let}#med#x = #e1#med#{kw in}#med#e2})
#(define (eelim v x1 e1 x2 e2) {#{kw elim}#(paren {#v;#med#x1.#thin#e1;#med#x2.#thin#e2})})
#(define (eseq e1 e2) {#e1#med;#med#e2})
#(define (with-row x v e) {#{kw with-row}#med#x = #v#med#{kw in}#med#e})
#(define (ealg x H e) {#{kw alg}#med#x = #H#med#{kw in}#med#e})
#(define (call-alg x e H) {#{kw call/alg}#med#x#med\{#{kw start}.#thin#e;#med#H\}})
#(define call-tail #{kw call/tail})
#(define Cont #{opname Cont})
#(define cont #{opname cont})
#(define unit #{kw unit})
#(define inl #{opname inl})
#(define inr #{opname inr})
#(define absurd #{opname absurd})
#(define (efix f x e) {#{kw fix}#med#f#med#x.#thin#e})
#(define use #{opname use})
#(define discharged #{opname discharged})
#(define valid #{opname valid})
#(define Capture #{opname Capture})
#(define upper #{opname upper})
#(define lower #{opname lower})
#(define tyUse #{opname tyUse})
#(define reg #{opname reg})
#(define unlocked #{opname unlocked})
#(define error #{opname error})
#(define pop-reg #{opname pop-reg})
#(define open-reg #{opname open-reg})
#(define Reg #{opname Reg})
#(define replace #{opname replace})
#(define pin #{opname pin})
#(define get-row #{opname get-row})
#(define global #{kw global})
#(define (来源请求 a)
    (span #:class "citation-needed"
        a
        (sup #:class "cn-tag" #:title "此论述需要补充可靠来源" "[来源请求]")))
#(define (todo a) {})

## 基础演算

比起裸的LC, ANF提供了天然的顺序语义, 在语言里有模态这种怎么都忽略不掉顺序的东西的时候能提供点清晰的视角.

基础演算就是标准的ANF, 这里省略了那些好补全而不影响下面介绍演算的部分:

$$
#(defsyn {Type} #'({A} {B}) #'(top bot {A + B} {A #to B})) \\
#(defsyn {Value} #'({v} {#{text Name } f} {#{text Name } x} {#{text Expr } e}) #'({x} unit {#inl v} {#inr v} (elam {x} {e}) (efix {f} {x} {e}))) \\
#(defsyn {Expr} #'({e} {#{text Value } v} {#{text Name } x}) #'({v} (elet {x} {e_1} {e_2}) (app {v_1} {v_2}) (eelim {v} {x_1} {e_1} {x_2} {e_2}) {#absurd v}))
$$

这里的函数箭头上可能之后会用来标模态, 比如$A #{to m,#rho} B$, 这是下面的事情了, 有时模态会省略, 此时读者应该容易补全之.

类型规则就是很朴素的STLC:

$$
#(defrule {v-unit}
    ---
    (: Gamma |-v unit top))
#(defrule {v-var}
    {x: A #in #Gamma}
    ---
    (: Gamma |-v {x: A}))
#(defrule {v-inl}
    (: Gamma |-v {v: A})
    ---
    (: Gamma |-v {#inl v: A + B}))
#(defrule {v-inr}
    (: Gamma |-v {v: B})
    ---
    (: Gamma |-v {#inr v: A + B}))
#(defrule {v-lam}
    (: Gamma {x: A} |- {e: B})
    ---
    (: Gamma |-v (elam {x} {e}) {A #to B}))
#(defrule {v-fix}
    (: Gamma {f: A #to B} {x: A} |- {e: B})
    ---
    (: Gamma |-v (efix {f} {x} {e}) {A #to B}))
#(defrule {t-let}
    (: Gamma |- {e_1: A}) (: Gamma {x: A} |- {e_2: B})
    ---
    (: Gamma |- (elet {x} {e_1} {e_2}) {B}))
#(defrule {t-app}
    (: Gamma |-v {v_1: A #to B}) (: Gamma |-v {v_2: A})
    ---
    (: Gamma |- (app v_1 v_2) {B}))
#(defrule {t-elim}
    (: Gamma |-v {v: A + B}) (: Gamma {x_1: A} |- {e_1: C}) (: Gamma {x_2: B} |- {e_2: C})
    ---
    (: Gamma |- (eelim {v} {x_1} {e_1} {x_2} {e_2}) {C}))
#(defrule {t-absurd}
    (: Gamma |-v {v: #bot})
    ---
    (: Gamma |- {#absurd v: A}))
$$

(手写rule即使满嘴糖也好麻烦 x_x (吐着白沫超小声bb))

还有一条比较特别的联通值和表达式的规则:

$$
#(defrule {t-val}
    (: Gamma |-v {v: A})
    ---
    (: Gamma |- {v: A}))
$$

区分值和表达式在之后的证明里会有点用.

## 值世界: 模态和区域

irinquia的模态和相关想法源于granule的模态系统, 但这种用纯模态追踪引用的系统要求精细的别名追踪, 复杂的限制(资源分配不得复制/必须传线性token), 以及会限制灵活和简单的类型推导. 所以irinquia的引用切成了更简单的内置ref类型和区域系统, 代价是需要有个特权的ref类型, 以及引用/值的区别不能代数化.

函数类型箭头上会带相应的用量和区域, 省略其中一个或者全部省略的时候表示这里不用关心被省略的那个, 至于具体省略的是哪个... 全靠变量名dwim, 遵循前人的传统.

### 用量模态和剩余上下文

irinquia的模态选择了类型内生的风格, 主要原因是irinquia最关心的是用量模态, 而工程直觉上用量模态就是类型自己的本征属性; 也有一点审美私货: 反正没标模态的类型也得有一套规则, 那何不直接让所有类型都有模态呢?

irinquia的演算里仅有的用量模态是 $\{0, 1\} #times \{0, 1, 1^*, #omega\}$, 分别表示用量的下界与上界: 是否必须使用, 还能使用几次. $(1, 0)$ 这个奇怪用量保留不仅为了对称性, 更重要的是有别的机制能用到. 这里$1^*$和$#omega$都表示可以任意使用, 区别在于$1^*$的用量还附带不可共享/不可复制, 结合区域系统一起保证, 而$#omega$是完全的自由复制.

有这么几个定义起来很无趣的运算, 不全的部分说明剩下来的部分是标准整数运算, 大部分运算其实都可交换:

$$
(l_1, u_1) #meet (l_2, u_2) = (#max(l_1, l_2), #min(u_1, u_2)) \\
(l_1, u_1) #lte (l_2, u_2) = l_2 #lte l_1 #land u_1 #lte u_2 \\
(l_1, u_1) + (l_2, u_2) = (#max(l_1, l_2), u_1 + u_2) \\
1+1=1+1^*=1^*+1^*=u+#omega=#omega \\
#(defcases {use} #'({l, 0} error) #'({l, 1} {(0, 0)}) #'({l, 1^*} {(0, 0)}) #'({l, #omega} {(0, #omega)})) \\
#(defcases #:op {#discharged(l, u) = (l = 0)} {#valid(l, u) = (l #lte u)} {#lower(l, u) = l} {#upper(l, u) = u})
$$

$1^*$为了保证不会被并行用, 普通的use会耗尽, 需要下文的pin来做到多次使用. 这些个运算可能被用于上下文里的剩余用量上, 这里定义剩余用量上的对应运算就是里面用量的运算的逐点版本, 如果逐点不能平凡定义, i.e. 变量集合不相等或者上下文里对应的变量类型不一样, 那就认为在这里会报错.

注意这里$#lte$有$1^*#lte#omega$, 允许这种弱化, 虽然显然但好像并没有那么平凡: 这里其实就是移除了$1^*$的不可并行限制而已.

类型的用量计算规则也很朴素:

$$
#(defcases {tyUse}
    #'(top {(0, #omega)}) #'(bot {(0, #omega)})
    #'({A + B} {#tyUse(A) #meet #tyUse(B)})
    #'({A #{to m} B} {m}))
$$

带了用量的类型判断不再能用一个简单的上下文决定, 而且其实变量在使用的过程中也会改变其剩余用量. 这里选择的是附加模态状态的风格: $#Gamma; #Delta_1 #vdash e: A #dashv #Delta_2$, 表示在上下文$#Gamma$中, $#Delta_1$的剩余用量在求值完$e$后剩余的用量是$#Delta_2$. 这里附加的剩余模态选择的是覆盖所有变量的风格, 对每个变量的初始值就是其类型的用量, 所以多数时候会直接省略不写, 只有在变化的时候才标出来, 以及不需要复用这个剩余用量变量的时候也可能省略之. 于是很多规则都要作点修补, 不那么平凡而稍微好处理的部分有这些:

$$
#(defrule {v-var}
    {x: A #in #Gamma} {#use(#Delta(x)) = m}
    ---
    (: Gamma ; Delta |-v {x: A} -| {#Delta[x := m]}))
#(defrule {t-app}
    (: Gamma ; {#Delta_1} |-v {v_1: A #{to (l, u)} B} -| {#Delta_2})
    (: Gamma ; {#Delta_2} |-v {v_2: A} -| {#Delta_3})
    ---
    (: Gamma ; {#Delta_1} |- (app {v_1} {v_2}) {B} -| {#Delta_3}))
#(defrule {t-let}
    (: Gamma ; {#Delta_1} |- {e_1: A} -| {#Delta_2})
    (: Gamma {x: A} ; {#Delta_2} |- {e_2: B} -| {#Delta_3} {x: m})
    {#discharged(m)}
    ---
    (: Gamma ; {#Delta_1} |- (elet {x} {e_1} {e_2}) {B} -| {#Delta_3}))
$$

容易看出, 在$#use(l, 0) = #error$的情况下, 加上所有类型都不会有$u=0$, 因为不能手写, 从而也不能从推导中得到, $u=0$这种情况其实只会用于变量确实用尽了的情况, 或者蕴含某种错误. 这样会丢掉idris2里用模态表示擦除的好处, 但这算是某种必要代价.

elim作为分支原语要处理分支结束之后的用量合并:

$$
#(defrule {t-elim}
    (: Gamma ; {#Delta_1} |-v {v: A + B} -| {#Delta_2})
    (: Gamma {x_1: A} ; {#Delta_2} |- {e_1: C} -| {#Delta_3} {x_1: m_1})
    (: Gamma {x_2: B} ; {#Delta_2} |- {e_2: C} -| {#Delta_4} {x_2: m_2})
    {#discharged(m_1)} {#discharged(m_2)}
    ---
    (: Gamma ; {#Delta_1} |- (eelim {v} {x_1} {e_1} {x_2} {e_2}) {C} -| {#Delta_3 #meet #Delta_4}))
$$

这里elim的选择其实有两种: 强制分支两边剩余用量相同, 或者现在选择的这种, 取两边剩余用量的meet. 考虑到所有改变用量上界的操作都会以相同的方式改变用量下界, 而进入elim时显然大家用量都相同, 因此在分支合并时, 会有这么几种情况, 不妨设$l_1 #lte l_2$:

- $m_1 = m_2$, $m_1 = (0, 0), m_2 = (0, 1)$, $m_1 = (0, 0), m_2 = (0, 1^*)$, 剩余所有情况下$l_1 = l_2 #implies m_1 = m_2$: 这种情况平凡合法
- $m_1 = (0, 0), m_2 = (1, 1)$或$m_1 = (0, 0), m_2 = (1, 1^*)$: 此时的meet是$(1, 0)$, 无法使用并且不合法, 实际实现时会有个early error, 演算里会在离开词法作用域时因为不满足discharged的要求而不合法
- $m_1 = (0, #omega), m_2 = (1, #omega)$: 此时的meet是$(1, #omega)$, 逻辑上没有问题: $m_1$仍然可以被使用, 并且$m_2$所在的分支尚未完成使用的义务
- 容易验证其他情况下不可能构造出一个初始的$m_0$, 使得$m_1$和$m_2$都从$m_0$可达.

absurd负责处理$#bot$的爆炸:

$$
#(defrule {t-absurd}
    (: {#Gamma_1} |-v {v: #bot} -| Delta)
    ---
    (: {#Gamma_1} |- {#absurd v: A} -| {#Delta[#forall x #in #Delta, x := (0, #omega)]}))
$$

注意到, 能在这一点上拿到$#bot$本身意味着这一点其实不可达, 那么一个不可达分支也不需要在乎用量代表的义务和限制, 直接全部豁免可以帮助其他分支, 避免留下幽灵义务, 也避免之前已经影响过上下文的运算影响其他分支. 当然实际情况会稍微复杂一点, 这些将会在接下来的行为世界里阐述.

在一些情况下可能会约定在必要的时候自动插入absurd来取消这些义务, 避免加入其他复杂的规则, 也保证所有的规则都由语法制导.

还有一个麻烦的事情: 函数. 函数需要处理的东西大致是这几样: 如何推导捕获集合, 如何通过捕获影响上下文, 以及如何从捕获集合中推出函数自身的用量.

$$
#(defrule {v-lam}
    {#Capture(m, #Delta_1, #Delta_{cap}, #Delta', #Delta_{keep})}
    (: Gamma {x: A} ; {#Delta_{cap}} |- {e: B} -| {#Delta'} {x: m_x})
    {#discharged(m_x)} {#discharged(#Delta')} {#upper(m) #not= 0}
    ---
    (: Gamma ; {#Delta_1} |-v (elam {x} {e}) {A #{to m} B} -| {#Delta_{keep}}))
#(defrule {v-fix}
    {#Capture((l, #omega), #Delta_1, #Delta_{cap}, #Delta', #Delta_{keep})}
    (: Gamma {f: A #{to (0, #omega)} B} {x: A} ; {#Delta_{cap}} |- {e: B} -| {#Delta'} {f: m_f} {x: m_x})
    {#discharged(m_x)} {#discharged(#Delta')}
    ---
    (: Gamma ; {#Delta_1} |-v (efix {f} {x} {e}) {A #{to (l, #omega)} B} -| {#Delta_{keep}}))
$$

这里的谓词Capture的定义就是单纯的约束切分出来的用量:

$$
#(let ((capCost #{opname capCost})
       (par #{opname par})
       (cnt #{opname cnt}))
  {#{lines
    #Capture(m, #Delta_1, #Delta_{cap}, #Delta', #Delta_{keep}) = \\
      #capCost(m, #Delta_{cap}, #Delta') + #Delta_{keep} #lte #Delta_1 #land #valid(#Delta_{cap}) #land #valid(#Delta_{keep})} \\
   #(defcases {capCost}
     #'({(l_f, u_f), (l_c, u_c), (l', u')} {(l_f #cdot l_c, #par(u_f) #cdot u_c)#med(u_c #lte u')})
     #'({(l_f, u_f), (l_c, u_c), (l', u')} {(l_f #cdot l_c, #cnt(u_f) #cdot u_c)#med(u' < u_c)})) \\
   #(defcases #:op {0 #cdot u = 0} {1 #cdot u = u} {#omega #cdot u = #omega (u #not= 0)}) \\
   #(defcases #:op {#par(1^*) = 1} {#par(u) = u (u #not= 1^*)}
       {#cnt(1^*) = #omega} {#cnt(u) = u (u #not= 1^*)})})
$$

即, 切分出来的用量加起来必须满足原始的用量, 并且拆分之后两部分的用量必须仍然都合法. 合法要求是为了防止这种情况: $(1, 1)$拆成$(1, 0)$和$(0, 1)$, 然后用$#bot$吸收掉$(1, 0)$的部分, 从而偷渡掉使用义务; 而切分只要求满足不要求相等其实以必要性而言只是因为$1^*$在加法里没有补, 两边加起来可能不能正好凑满$1^*$的用量, 比如$(0, 1^*)$捕获在$(0, 1)$闭包里只能凑出$(0, 1)$用量, 审美上... 其实要求相等会更好, 虽然也有认为相等需要靠凑所以自然地要求满足用量就好的审美.

计算闭包中的捕获在闭包的用量下最终会有何种用量比较复杂: 下界本身很平凡, 但是上界有$1^*$模态, 所以需要考虑区分并行和串行使用的问题.

对于没有标注的部分, 这里约定用量默认在$#Delta_{cap}$里取得使$e$里的使用合法, i.e. 取所有路径的和的最小值, 并且尽量在$#Delta_{keep}$中取出合法的最大值来凑等号, 虽然这一约定未必会用到. 这里也同时约定不管出于什么情况, 闭包里用过的变量就算是其捕获, 不论实际捕获了何种用量: 考虑`(absurd (some-bot)) (use y)`这样的代码, `y`捕获到的用量完全可以就是0.

函数的用量$m$并不直接由类型推导唯一确定, 这是刻意的, 考虑这种情况:

```irinquia
(let ((var (mk-usage-1-omega))
      (func (lambda () (use var))))
  (maybe (use var)))
```

这里func的用量下界既可以是0也可以是1, 取决于之后是否有代码帮func履行了下界义务, 或者说决定了var在之后是否还有下界义务. 演算里不希望丢掉这一自由度, 因此不直接决定这一用量. 上界倒是不论如何其实都唯一决定 --- 没有意义把$#omega$的上界捕获成1, 上界是1的捕获完也只能在$#Delta_{keep}$里留下0上界. 实践里这一部分会在演算里显式给出, 或者让用户手动填个1.

fix的部分和lam基本一致, 区别在于函数的上界固定是$#omega$, 毕竟这个函数是用前件里的$e$拼出来的, 而且是前件里的$f$, 在调用时天然会被调用者用一次, 然后出现在参数里一次, 因此必须有$#omega$的上界. 而规则里$f$下界是0也很显然: 下界的义务最多是1, 而调用时已经使用过了, 所以必然是0.

### 区域

irinquia里没有特别的区域开始标记: let和elim之类的构造本来就足够作为区域标记. 但是有些NLL里同款的经典问题, 必须能够提早结束区域才能解决:

```irinquia
(define (nll-1 [v I32])
  (let ((vr (.& v)))
    (use vr)
    (set! v 0)))

(define (nll-2 [m (HashMap I32 I32)] [k I32])
  (let (((lease vr) (get m k)))
    (elim vr
      ((Some v) (g v))
      ((None) (insert m k 0)))))

(define (nll-3 [m (HashMap I32 I32)] [k I32])
  (let (((lease vr) (get m k)))
    (elim vr
      ((Some v) v)  ;; 注意这里返回的也是引用
      ((None) (insert m k 0)))))
```

演算里这里给个提前结束区域的东西其实就可以解决问题. 具体实现上... 考虑到NLL的先例有一大堆麻烦, irinquia只是暴露了pop-reg, 并没有做复杂的何时结束区域的推导. nll-3遇到的问题会更大一点, 直接解决需要更精细的生命周期管理, 按对象来源追踪. 这会引来更大的麻烦. 所以irinquia其实会使用另一套API, 在下面的行为世界里介绍.

数学上, irinquia的区域系统也是一种模态, 上下文里会附加一个区域栈, i.e. $#Gamma; R #vdash e: A #dashv R'$, 用来记录区域的变化, 默认规则里写的区域变量不在任何区域栈里, 要在的话需要手动写出 --- 和上下文的规则一样. 几乎所有规则都不会动区域栈, 毕竟是词法区域, 不过需要兼容动区域栈的情况所以还是得费心写出来. 区域和用量模态在上下文的语法里确实不是很可分, 和函数箭头上的一样, 全靠变量名dwim.

大部分规则基本长这样, 其他规则读者应该很容易补全:

$$
#(defrule {t-let}
    (: Gamma ; {R_1} rho |- {e_1: A} -| {R_2})
    (: Gamma {x: A} ; {R_2} |- {e_2: B} -| {R_3})
    {#rho < #reg(B)}
    ---
    (: Gamma ; {R_1} |- (elet {x} {e_1} {e_2}) {B} -| {R_3 #setminus #rho}))
#(defrule {t-elim}
    (: Gamma ; {R_1} |-v {v: A + B} -| {R_2})
    (: Gamma {x_1: A} ; {R_2} rho |- {e_1: C} -| {R_3})
    (: Gamma {x_2: B} ; {R_2} rho |- {e_2: C} -| {R_4})
    {#rho < #reg(C)}
    ---
    (: Gamma ; {R_1} |- (eelim {v} {x_1} {e_1} {x_2} {e_2}) {C} -| {(R_3 #meet R_4) #setminus #rho}))
$$

这里把两个部分的规则都列出来是因为引入新区域的时机不大一样. 不过解释成语法上带等号的需要立即计算所以会在等号后面的表达式计算时引入区域, 不带等号的会在引入变量时引入, 这样应该在时机上没有歧义了. 这里完整的规则还需要带用量模态, 不过补全这些部分很简单而且不会引入歧义.

elim还是得为bot作出妥协: 可达的部分两边的区域栈必须一样, 少数情况不一样不会出事, 但这些情况总是可以在一边pop直到真的一样; 但是不可达的分支把区域弄成什么样都没问题, 所以还是得和用量一样考虑meet. 不过好事是区域栈比用量好处理得多, 毕竟区域栈只代表当前可以用什么, 而用量还要考虑以后的义务; 这样, 只要证明当前区域不可达, 那就只需要输出一个特殊的区域栈就行:

$$
#(defrule {t-absurd}
    (: Gamma ; {R_1} |-v {v: #bot} -| {R_2})
    ---
    (: Gamma ; {R_1} |- {#absurd v: A} -| {R_#bot}))
$$

对应的, 相关运算这么定义, 这里$#meet$可交换:

$$
#(defcases #:op {R #meet R = R} {R_1 #meet R_2 = #error} {R #meet R_#bot = R}) \\
R_#bot, #rho = R_#bot
$$

换言之, $R_#bot$是一个特殊的哑元, 不会被加入和移除区域的运算改变, 在meet里也是静默被吞掉. 而meet其实只是换皮的检查相等性而已.

然后是pop-reg, 专门用于提前结束区域的primitive, 在结束区域的同时也把区域里的所有变量的上界屏蔽掉避免使用, 下界还需要保留, 因为若有未履行的义务, 还需要等待之后报错, 当然也可以立即报错并且也清零下界, 只是写起来会有点复杂:

$$
#(defsyn {Expr, for regions} #'({e_1} {e_2}) #'(pop-reg (eseq {e_1} {e_2}))) \\
#(defrule {t-seq}
    (: Gamma ; {#Delta_1} ; {R_1} |- {e_1: #top} -| {#Delta_2} ; {R_2})
    (: Gamma ; {#Delta_2} ; {R_2} |- {e_2: A} -| {#Delta_3} ; {R_3})
    ---
    (: Gamma ; {#Delta_1} ; {R_1} |- (eseq {e_1} {e_2}) {A} -| {#Delta_3} ; {R_3}))
#(defrule {t-popregion}
    ---
    (: Gamma ; Delta ; {R} rho |- {#pop-reg: #top}
        -| {#Delta[#forall x, #reg(#Gamma(x)) #lte #rho, x := (#lower(x), 0)]} ; {R}))
$$

这里所有的区域检查都只检查当前区域, 算是某种归纳法: 假设之前的都没问题, 那当前区域里最多有当前区域和外部区域的, 当前区域pop的时候失效的也只有当前区域里的, 所以也只需要处理掉当前区域里的, 剩下的部分也都没问题. 至于会不会误伤实际上正确的代码, 只能说类型系统就是用来误伤正确代码换取通过的代码都正确的.

以及有一条$#(eseq {e_1} {e_2})$, 表示顺序执行, 几乎就是专门让演算里能写pop region的: 不然要pop region的话就不能干别的, 也没法多次pop region, 毕竟传统ANF里引入顺序执行的let方式在这里会引入区域. 当然也有别的绕过方法, 比如把区域换用另一个原语显式引入, 不过几种方法的工作量毕竟差不多. 显式引入虽然在演算里更灵活, 但这一灵活性很难在语言里得到, 毕竟语言要考虑能写, 要默认引入区域然后做显式不引入, 规则又复杂又容易让用户出幻觉, 不如演算里也用更贴近语言的表示, 而且显式和隐式引入其实有很简单的相互对应.

### 引用, 和区域模态

irinquia的引用与rust一样只有简单的write^share, 毕竟模态系统也只有简单的几轴, 不需要在引用上加复杂的特性. 而且正好$#omega$用量和$1^*$用量可以对应共享和独占, 所以引用的可变性也顺便由其模态表达: 不能表达的时候再改好了.

类型和表达式的语法需要拓展一下, 用于引用, 也用于为区域加入的神秘妙妙小东西:

$$
#(defsyn {Type, for refs} #'({A} {#{text Usage } m} {#{text Region } #rho})
    #'({&[m, #rho] A} {#rhd_#rho A})) \\
#(defsyn {Expr, for refs} #'({#{text Name } x} {#{text Value } v_1} {#{text Value } v_2} {#{text Region } #rho})
    #'({v_1.*} {x.&_#rho} {x.&!_#rho} {#replace v_1 v_2} {#pin_#rho x})) \\
#(defcases {tyUse} #'({&[m, #rho] A} {m}) #'({#rhd_#rho A} {(0, #upper(#tyUse(A)))}))
$$

引用和区域上的模态标注有时会省略, 如果它们容易看出的话, 同样的, 只省略一个的情况下一般写法会有足够的区分度(~~但愿如此~~). 以及取引用和pin上的区域标注多数时候会省略, 默认取在/pin在栈顶的区域上.

这里稍微拓展了一下区域$#rho$, 除了作为区域id之外, 还附带当前区域中被锁住的变量集合, 以及锁的模态, 用于确定是独占锁还是共享锁, 模态只使用模态的上界部分, 当且仅当没有被锁住时为0.

对于引用的部分, 基本的规则很简单, 也很直观:

$$
#unlocked(u, r) = (r = 0) #lor (u = #omega #land r = #omega) \\
#(defrule {v-var}
    {x: A #in #Gamma} {#use(#Delta(x)) = m} {#unlocked(#upper(#Delta(x)), R(x))}
    ---
    (: Gamma ; Delta ; {R} |-v {x: A} -| {#Delta[x := m]} ; {R}))
#(defrule {t-deref}
    (: Gamma ; {#Delta_1} |-v {v: &A} -| {#Delta_2}) {#upper(#tyUse(A))=#omega}
    ---
    (: Gamma ; {#Delta_1} |- {v.*: A} -| {#Delta_2}))
#(defrule {t-ref-share}
    {#upper(#Delta(x)) #not= 0} {x: A #in #Gamma} {#rho#in R} {#rho #lte #min(#reg(A), #reg(x))} {R(x) #not= 1^*}
    ---
    (: Gamma ; Delta ; {R} |- {x.&_#rho: &[(0, #omega), #rho] A} -| Delta ; {R[#rho(x) := #omega]}))
#(defrule {t-ref-mut}
    {#upper(#Delta(x)) #not= 0} {x: A #in #Gamma} {#rho#in R} {#rho #lte #min(#reg(A), #reg(x))} {R(x) = 0}
    ---
    (: Gamma ; Delta ; {R} |- {x.&!_#rho: &[(0, 1^*), #rho] A} -| Delta ; {R[#rho(x) := 1^*]}))
#(defrule {t-replace}
    (: Gamma ; {#Delta_1} |-v {v_1: &[(0, 1^*)] A} -| {#Delta_2})
    (: Gamma ; {#Delta_2} |-v {v_2: A} -| {#Delta_3})
    ---
    (: Gamma ; {#Delta_1} |- {#replace v_1 v_2: A} -| {#Delta_3}))
$$

这里$R(x)$的记法有些复杂, 定义成$R(x) = #min_{#rho(x)#not=0}\{#rho(x)\}$, 且$R[#rho(x) := m]$表示将$#rho$中的$x$模态替换为$m$, 前件里必须有$#rho#in R$.

#{todo 补完引用的这部分}

区域模态基本是为了$1^*$用量加入的. 和用量模态一样, 一个类型的区域是其内生的, 绝大部分类型的区域都是全局区域, 只有引用和在泛型里带上区域这种类型会有非全局的区域. 把区域模态也变成内生主要是为了对称性, 完全可以有其他写法来解决同一个问题, 只是这么加一下会更优雅而已. 利用区域中为了引用加入的变量锁机制和类型上的$#rhd_#rho A$模态更改算子, 可以实现通过pin在一个区域内复制一个$1^*$用量变量的副本供函数调用和传递, 同时不破坏$1^*$用量的不共享性质, 于是独占引用可以利用这一机制传递. 允许独占引用传递当然有很多方案, 这一方式只是改动得少而相对比较契合irinquia的调性而已.

$$
#(defcases {reg}
    #'(top {#global}) #'(bot {#global})
    #'({A + B} {#min(#reg(A), #reg(B))})
    #'({A #{to m,#rho} B} {#rho}) #'({&[m, #rho] A} {#rho})
    #'({#rhd_#rho A} {#rho})) \\
#(defcases #:op
    {#rhd_#rho A = #error (#neg(#rho #lte #reg(A)))}
    {#rhd_#rho #top = #top} {#rhd_#rho #bot = #bot}
    {#rhd_#rho(A + B) = (#rhd_#rho A) + (#rhd_#rho B)}
    {#rhd_{#rho_2}(#rhd_{#rho_1} A) = #rhd_{#rho_2} A}
    {#rhd_#rho(&[m, #rho_0] A) = &[(0, #upper(m)), #rho] A}
    {#rhd_#rho(A #{to m,#rho_0} B) = A #{to (0, #upper(m)),#rho} B}) \\
#(defrule {t-pin}
    {1^* #lte #upper(#Delta(x))} {x: A #in #Gamma} {#rho #in R} {#rho #lte #reg(x)} {R(x) = 0}
    ---
    (: Gamma ; Delta ; {R} |- {#pin_#rho x: #rhd_#rho A} -| Delta ; {R[#rho(x) := 1^*]}))
#(defrule {v-lam}
    {#Capture(m, #Delta_1, #Delta_{cap}, #Delta', #Delta_{keep})}
    {#forall y #in #Delta_{cap}, #upper(#Delta_{cap}(y)) #not= 0 #implies #unlocked(#upper(#Delta_1(y)), R(y))}
    {#rho_f = #min_{#upper(#Delta_{cap}(y)) #not= 0} \{#reg(#Gamma(y))\}}
    (: Gamma {x: A} ; {#Delta_{cap}} ; {#emptyset} |- {e: B} -| {#Delta'} {x: m_x} ; {R_{out}})
    {R_{out} #in \{#emptyset, R_#bot\}} {#discharged(m_x)} {#discharged(#Delta')} {#upper(m) #not= 0}
    ---
    (: Gamma ; {#Delta_1} ; {R} |-v (elam {x} {e}) {A #{to m,#rho_f} B} -| {#Delta_{keep}} ; {R}))
$$

#{todo 补完区域模态相关的规则}

## 行为世界: 签名和袋鼠

行为世界里其实只有很简单的二分图协议, 实现协议的代数, row, 临时在row里安装代数的with-alg, 以及调用row里的代数/方法的call/alg. 效用, 普通的方法集合之类的各种常见应用都很容易模拟出来. 这种稍微复杂点的session type协议的好处是其实可以吞掉一切effect控制流, 函数, 和别的复杂东西, 统统用纯粹而统一的协议代替, 这样所有非局部控制流就可以用同一套优化/策略选择系统, 并且elab或者做什么的时候也不需要考虑一堆分立的复杂东西.

协议的二分图里, 这里约定节点其实只是在结构上用于聚合边, 而边对应在某一端执行的代码: 作为一个会话类型的协议, 当然地会话的建模分为两端, 一端是会话的发起者~~(styx/冥河)~~, 一端定义如何回应发起者的请求~~(lethe/忘川)~~, 以及也许向发起端发送请求. 不少东西对两端对称, 此时会有此岸/彼岸的称呼, 表示当前所在的一端/另一端. 在数学上, 两端的定义是完全一样的:

$$
#{text Node}(N) ::= \{ l_i(A_i) #leadsto X_i (X_i #in N) \} \mid #bot \\
#{lines
  #{text Sig} ::= (P, D, p_0)#med#{text where } \\
  V_P #cap V_D = #emptyset \\
  P : V_P #to #{text Node}(V_D) \\
  D : V_D #to #{text Node}(V_P) \\
  p_0 #in V_P}
$$

边自己在每个节点上通过名称来索引, i.e. 定义里的$l_i$, 并且都接受参数, i.e. 定义里的$A_i$, 这里的参数出于简洁都只用了一个类型, 协议里不大能currying, 所以需要多参的时候演算里会用tuple包, 而实际实现里本来就有真的多参. 协议里的边都是直接跳出, 毕竟结构上在一条边里跳到另一条边后, 并没有直接的返回跳出点这种操作.

这里的Sig是个抽象的Kind/Type 2, 具体的签名需要符合这一形状. 每个具体签名本身是一个类型, 而每个代数实例是对应的值.

$$
#(defsyn {Type, protocols} #'({S} {E}) #'({S[E]})) \\
#(defsyn {Ctx, protocols} #'({#{text NodeSet } U})
    #'({#Gamma, #cont: #Cont_S^U[q, B]})) \\
#(defsyn {Handler} #'({H} {q} {l} {x} {e}) #'({\{ q.l(x).#thin e \}})) \\
#(defsyn {Expr, protocols} #'({e} {x} {v} {l} {H})
    #'((ealg {x} {H} {e}) (call-alg {x} {e_0} {H}) {#call-tail l#med v}))
$$

$$
#{lines
  #Gamma; E #vdash_h H : (S, U, B) #equiv #forall u #in U,#med (l(A) #leadsto q) #in S(u): \\
  (S(q) = \{ ... \} #implies (q.l(x).#thin e) #in H #land (#Gamma #setminus \{#cont\}), x: A, #cont: #Cont_S^U[q, B]; E #vdash e: B) \\
  #land (S(q) = #bot #implies (q.l(x).#thin e) #in H #land (#Gamma #setminus \{#cont\}), x: A; E #vdash e: B)}
$$

$$
#(defrule {t-alg}
    {B_D #in \{#bot, B\}}
    {#Gamma; E_{alg}, x: S[E_{alg}] #vdash_h H_D : (S, V_P, B_D)}
    (: {#Gamma #setminus \{#cont\}} {x: S[E_{alg}]} ; {E} |- {e: B})
    ---
    (: Gamma ; {E} |- (ealg {x} {H_D} {e}) {B}))
#(defrule {t-call-alg}
    {E(x) = S[E_{alg}]}
    {E_{alg} #subseteq E}
    {U #subseteq V_D}
    (: {#Gamma #setminus \{#cont\}} {#cont: #Cont_S^U[p_0, C]} ; {E} |- {e_0: C})
    {#Gamma; E #vdash_h H_P : (S, U, C)}
    ---
    (: Gamma ; {E} |- (call-alg {x} {e_0} {H_P}) {C}))
#(defrule {t-call-tail}
    {#cont: #Cont_S^U[q, B] #in #Gamma}
    {(l(A) #leadsto X) #in S(q)}
    {X #in U}
    (: Gamma |-v {v: A})
    ---
    (: Gamma ; {E} |- {#call-tail l#med v: B}))
#(defrule {t-let}
    (: {#Gamma #setminus \{#cont\}} ; {E} |- {e_1: A})
    (: Gamma {x: A} ; {E} |- {e_2: B})
    ---
    (: Gamma ; {E} |- (elet {x} {e_1} {e_2}) {B}))
#(defrule {t-seq}
    (: {#Gamma #setminus \{#cont\}} ; {E} |- {e_1: #top})
    (: Gamma ; {E} |- {e_2: B})
    ---
    (: Gamma ; {E} |- (eseq {e_1} {e_2}) {B}))
$$

对于签名的一些处理要求考虑图论的性质, 比如桥边上可以开始跨边的region, 延续到整个会话结束.

$$
#{lines
  e#med#dom#med w #equiv #forall \pi : p_0 #leadsto^* w,#med e #in \pi \\
  #Reg(w) = [ #rho_e \mid e#med#dom#med w ] \\
  #forall e' = (u', l'(A') #leadsto v'),#med #rho_e #in A' #implies e#med#dom#med v'}
$$

#{todo 其实还有一堆需要决定的地方, 比如, 通向非终结节点的边不是很需要在乎类型, 因为参数就是另一边的代码块的起始, 但是通向终结节点的边需要带整个对端call/alg或者with-sig的返回值, 并且显然这个返回值需要保持一致, 这一点很脑壳疼. 而且signature应该是定义图结构, 这里好像并不是那么有定义图结构的样子. 事实上之前还有结合图分析, 允许call/alg根据进入节点的不同在可以区分的终结节点里使用不同类型的想法, 但这些好像都好复杂, 都需要再思考一下. 抽象的Signature是个Type 2, 因为具体的签名才是Type, 代数本身是某个具体签名的实例.

而且好像这里对函子就是普通函数的定义也需要思考, 总之整个行为世界好像都需要更充分的考虑.}

### 行, 和行多态

大部分时候代数注册于当前的词法行里, 这样可以使用lexa的方式做激进的内联优化, 也避免了经过参数, 从而避免了绑架abi, 毕竟参数的abi和心智模型都十分固定, 并非等闲能够触碰, 至少写进参数的东西需要很强的语义规定才有可能删. 虽然现在的动态行和优化很可能往参数里塞点什么额外的东西, 只有在需要固定abi时才会生成固定的版本, 但是这和删参数是两个不同的世界.

演算里的所有行和行约束都只是简单的存在性约束, 并且行是词法控制的栈. 有那么几个相关的定义:

$$
#(defsyn {Expr, rows} #'({e} {#{text Name } x} {#{text Value } v})
    #'((with-row {x} {v} {e}) {#get-row x})) \\
#(defsyn {Row} #'({E} {#{text row tail } #vareps} {#{text type annotation } x: A})
    #'(emptyset vareps {E, x: A})) \\
#(defcases #:op {(E, x: A)(x) = A} {(E, y: B)(x) = E(x) (y#not=x)} {#vareps(x) = #emptyset(x) = #error}) \\
#(defcases #:op {#emptyset#subseteq E} {#vareps#subseteq E = #vareps#in E}
    {(E_1, x: T)#subseteq E_2 = (E_2(x) = T) #land E_1 #subseteq E_2})
$$

这里行尾反而位于栈底, 这样行尾里的元素就是最低优先考虑的了. 行里的$x$是行的id, 由于行需要可以作为单态的值传递, 作为其键的id需要满足几个要求: 静态可知, 可以判定相等, 并且单态. 具体的id组成在实际的语言设计里其实很脏, 而且不需要漏到演算里, 所以这里就不写出来了, 单纯标定一下要求, 足够做证明就行.

操作row的原语只有`with-row`一个, 以及有些配套的规则:

$$
#(defrule {t-with-row}
    (: Gamma |-v {v: A}) {#tyUse(A) = (0, #omega)} {#reg(A) = #global} (: Gamma ; {E} {x: A} |- {e: B})
    ---
    (: Gamma ; {E} |- (with-row {x} {v} {e}) {B}))
#(defrule {t-get-row}
    {E(x) = A}
    ---
    (: Gamma ; {E} |- {#get-row x: A}))
#(defrule {v-lam}
    (: Gamma {x: A} ; {E} |- {e: B})
    ---
    (: Gamma |-v (elam {x} {e}) {A #{to E} B}))
#(defrule {t-app}
    (: Gamma |-v {v_1: A #{to E'} B}) (: Gamma |-v {v_2: A})
    {E' #subseteq E}
    ---
    (: Gamma ; {E} |- {v_1 v_2: B}))
$$

irinquia的行没有做复杂的东西, 包括交换/帧规则, 或者捕获之类的东西, 主要是为了简化#{footnote ~~事到如今才想起来base lang的目标包括简洁吗~~}, 毕竟irinquia的行里确实不承载什么复杂的东西. 词法捕获在演算里可以直接表现为在外层用变量get-row, 然后捕获变量的函数直接在里面接回去:

```irinquia
(let ((v-y (get-row y)))
  (lambda (args...)
    (with-row ((y v-y))
      body...)))
```

关于行里的元素的用量之类的问题, 这些会在下一节里讨论.

## ~~两大世界体系的对话~~

$$
#(defsyn {Type, modal protocols} #'({S} {m} {#rho} {E}) #'({S[m, #rho, E]})) \\
#(defsyn {Expr, graph regions} #'({e} {#rho_e}) #'({#open-reg #rho_e})) \\
#(defcases {tyUse} #'({S[m, #rho, E]} {m})) \\
#(defcases {reg} #'({S[m, #rho, E]} {#rho})) \\
#rhd_#rho(S[m, #rho_0, E]) = S[(0, #upper(m)), #rho, E] (#rho #lte #rho_0)
$$

$$
#{lines
  #Gamma; #Delta; L; E #vdash_h H : (S, U, B) #dashv #Delta_{out}; R_{out} #equiv #forall u #in U,#med (l(A) #leadsto q) #in S(u): \\
  (S(q) = \{ ... \} #implies (q.l(x).#thin e) #in H #land (#Gamma #setminus \{#cont\}), x: A, #cont: #Cont_S^U[q, B]; #Delta, x: #tyUse(A), #cont: (1, 1); #Reg_L(q); E #vdash e: B #dashv #Delta_q, x: m_x, #cont: m_k; R_q #land #discharged(m_x) #land #discharged(m_k)) \\
  #land (S(q) = #bot #implies (q.l(x).#thin e) #in H #land (#Gamma #setminus \{#cont\}), x: A; #Delta, x: #tyUse(A); #Reg_L(q); E #vdash e: B #dashv #Delta_q, x: m_x; R_q #land #discharged(m_x) #land #forall #rho_e #in #Reg(q),#med #rho_e #not#in B) \\
  #land #Delta_{out} = #meet_q #Delta_q #land R_{out} = #meet_q (R_q #setminus #Reg(q))}
$$

$$
#(defrule {t-alg}
    {#Capture(m, #Delta_1, #Delta_{cap}, #Delta', #Delta_{keep})}
    {#forall y #in #Delta_{cap}, #upper(#Delta_{cap}(y)) #not= 0 #implies #unlocked(#upper(#Delta_1(y)), R_1(y))}
    {#rho_{cap} = #min_{#upper(#Delta_{cap}(y)) #not= 0} \{#reg(#Gamma(y))\}}
    {B_D #in \{#bot, B\}}
    {B_D = #bot #implies #rho_a = #rho_{cap} #land R_e = R_1}
    {B_D = B #implies #rho_a = #min(#rho_{cap}, #rho_{alg}) #land R_e = (R_1, #rho_{alg}) #land #rho_{alg} #not#in B}
    {m_{self} = (#{text if } #upper(m) = #omega #{text then } (0, #omega) #{text else } (0, 0))}
    {#Gamma; #Delta_{cap}, x: m_{self}; L; E_{alg}, x: S[m, #rho_a, E_{alg}] #vdash_h H_D : (S, V_P, B_D) #dashv #Delta', x: m_x; R_{out}}
    {#discharged(#Delta')} {R_{out} #in \{#emptyset, R_#bot\}} {#upper(m) #not= 0}
    (: {#Gamma #setminus \{#cont\}} {x: S[m, #rho_a, E_{alg}]} ; {#Delta_{keep}} {x: m} ; {R_e} ; {E} |- {e: B} -| {#Delta_2} {x: m'_x} ; {R_2})
    {#discharged(m'_x)}
    ---
    (: Gamma ; {#Delta_1} ; {R_1} ; {E} |- (ealg {x} {H_D} {e}) {B} -| {#Delta_2} ; {R_2 #setminus #rho_{alg}}))
#(defrule {t-with-row}
    (: Gamma ; {#Delta_1} ; {R_1} |-v {v: A} -| {#Delta_2} ; {R_1})
    {#reg(A) #in R_1 #cup \{#global\}}
    (: Gamma ; {#Delta_2} {x: #tyUse(A)} ; {R_1} ; {E} {x: A} |- {e: B} -| {#Delta_3} {x: m_x} ; {R_2})
    {#discharged(m_x)}
    ---
    (: Gamma ; {#Delta_1} ; {R_1} ; {E} |- (with-row {x} {v} {e}) {B} -| {#Delta_3} ; {R_2}))
#(defrule {t-get-row}
    {E(x) = A} {#reg(A) #in R #cup \{#global\}} {#use(#Delta(x)) = m}
    ---
    (: Gamma ; Delta ; {R} ; {E} |- {#get-row x: A} -| {#Delta[x := m]} ; {R}))
#(defrule {t-call-alg}
    {E(x) = S[m, #rho_a, E_{alg}]} {#rho_a #in R_1 #cup \{#global\}} {E_{alg} #subseteq E} {U #subseteq V_D}
    {#use(#Delta_1(x)) = m_{in}}
    (: {#Gamma #setminus \{#cont\}} {#cont: #Cont_S^U[p_0, C]} ; {#Delta_1[x := m_{in}]} {#cont: (1, 1)} ; {R_1} ; {E} |- {e_0: C} -| {#Delta_{mid}} {#cont: m_k} ; {R_{mid}})
    {#discharged(m_k)}
    {#Gamma; #Delta_{mid}; L; E #vdash_h H_P : (S, U, C) #dashv #Delta_{out}; R_{out}}
    {#Delta_2 = (#{text if } #upper(#Delta_1(x)) = 1^* #{text then } #Delta_{out}[x := (0, 1^*)] #{text else } #Delta_{out})}
    ---
    (: Gamma ; {#Delta_1} ; {R_1} ; {E} |- (call-alg {x} {e_0} {H_P}) {C} -| {#Delta_2} ; {R_{out}}))
#(defrule {t-open-reg}
    {#cont: #Cont_S^U[q, B] #in #Gamma}
    {e = (l(A) #leadsto X) #in S(q)}
    {e#med#dom#med X}
    {#rho_e #not#in R}
    ---
    (: Gamma ; Delta ; {R} ; {E} |- {#open-reg #rho_e: #top} -| Delta ; {R} {(#rho_e, #emptyset)}))
#(defrule {t-call-tail}
    {#cont: #Cont_S^U[q, B] #in #Gamma}
    {#use(#Delta_1(#cont)) = (0, 0)}
    {(l(A) #leadsto X) #in S(q)}
    {X #in U}
    (: Gamma ; {#Delta_1[#cont := (0, 0)]} ; {R_1} |-v {v: A} -| {#Delta_2} ; {R_1})
    {#Reg(X) #subseteq R_1}
    {#forall #rho_e #in #Reg(X),#med #{text owned}(#rho_e) #implies R_1(#rho_e) #lte L_{#rho_e}}
    {S(X) = #bot #implies #discharged(#Delta_2)}
    {#Delta_{out}; R_{out} = (#{text if } S(X) = #bot #{text then } #Delta_#bot; R_#bot #{text else } #Delta_2; R_1)}
    ---
    (: Gamma ; {#Delta_1} ; {R_1} ; {E} |- {#call-tail l#med v: B} -| {#Delta_{out}} ; {R_{out}}))
$$

## 泛型

囿于native的限制, irinquia只做一阶泛型. 想要高阶泛型可以去隔壁gc/image世界加拓展: 那里的限制比较稀薄, 也不很查具体挡住泛型的这些东西. 当然除了native不好单态化/栈上直接传值之外, 高阶泛型还有一堆问题, 比如region天然子类型所以直接吃soundness问题, 以及类型推导不可判定, 让很多就是为了类型推导做出的语言妥协非常尴尬.

$$
#(defsyn {Type, generics} #'({#{text Kind } K} {F} {#{text Name } x}) #'({#Sum_{x: K} F(x)} {#Prod_{x: K} F(x)}))
$$

虽然这里可用的kind其实在不同情况下很受限:

#{todo 补全之}

## 小步语义

## 细节, 和脏东西

~~细节本身就是脏东西 (x)~~

irinquia有套其实演算里不怎么喜欢说的kind/type2 subtyping, 因为使用范围窄而且很固定所以不会出事: $Sig <: Type <: Unsized$. 递归类型的自引用其实就是这么解决的: 在递归类型里, 其自身的kind是Unsized, 所以不让直接递归.

一个工程糖是drop: `auto/drop`会在很多场景下自动调用, 帮仍有使用义务的线性变量调用它们定义的drop, 当然没有定义的只能报错. `#:drop`边也会在可以丢弃的协议状态里自动添加, 并且在丢弃的场景下自动调用. 这些drop还会自动级联调用上级栈帧里当前的drop, 演算里可以认为是给每个有此需要的函数加上了一个prev-drop参数. 这样在实用上会减少很多线性义务的繁文缛节, 虽然这些糖并不存在于演算里.
